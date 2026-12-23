"""Differentiable Monte Carlo state evolution for fixed general-core AMP."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Literal

import torch
from torch import Tensor, nn

from .core_maps import core_derivative, core_map
from .linalg import PSDConfig, PSDDiagnostics, psd_sqrt, symmetric_pinv


InitializationKind = Literal["matched", "mismatched", "correlated_unit_variance"]


@dataclass(frozen=True)
class InitializationConfig:
    kind: InitializationKind
    rho: float | None = None
    mixing: Tensor | None = None
    noise_scale: float | None = None


@dataclass(frozen=True)
class StateEvolutionConfig:
    mode_sizes: tuple[int, ...]
    nu: float
    horizon: int
    sample_count: int
    psd: PSDConfig = PSDConfig()
    force_m_equals_q: bool = False
    jacobian_method: str = "analytic"

    def __post_init__(self) -> None:
        if len(self.mode_sizes) < 3:
            raise ValueError("Multilinear AMP requires at least three modes.")
        if any(size <= 0 for size in self.mode_sizes):
            raise ValueError("All mode sizes must be positive.")
        if self.nu <= 0:
            raise ValueError("nu must be positive.")
        if self.horizon < 0:
            raise ValueError("horizon must be nonnegative.")
        if self.sample_count <= 0:
            raise ValueError("sample_count must be positive.")


@dataclass
class GaussianNoiseBank:
    """All base Gaussian draws for reparameterized, common-random-number SE."""

    planted: tuple[Tensor, ...]
    initial: tuple[Tensor, ...]
    innovations: tuple[Tensor, ...]
    seed: int | None = None

    @classmethod
    def generate(
        cls,
        latent_dimensions: Sequence[int],
        horizon: int,
        sample_count: int,
        seed: int,
        *,
        dtype: torch.dtype = torch.float64,
        device: torch.device | str = "cpu",
    ) -> "GaussianNoiseBank":
        generator = torch.Generator(device="cpu")
        generator.manual_seed(seed)

        def draw(*shape: int) -> Tensor:
            return torch.randn(shape, generator=generator, dtype=dtype).to(device)

        planted = tuple(draw(sample_count, d) for d in latent_dimensions)
        initial = tuple(draw(sample_count, d) for d in latent_dimensions)
        innovations = tuple(
            draw(horizon + 1, sample_count, d) for d in latent_dimensions
        )
        return cls(planted, initial, innovations, seed=seed)

    def validate(
        self,
        latent_dimensions: Sequence[int],
        horizon: int,
        sample_count: int,
    ) -> None:
        order = len(latent_dimensions)
        if not (
            len(self.planted) == len(self.initial) == len(self.innovations) == order
        ):
            raise ValueError("Noise bank has the wrong number of modes.")
        for mode, dimension in enumerate(latent_dimensions):
            if tuple(self.planted[mode].shape) != (sample_count, dimension):
                raise ValueError(f"Planted noise has the wrong shape in mode {mode}.")
            if tuple(self.initial[mode].shape) != (sample_count, dimension):
                raise ValueError(f"Initial noise has the wrong shape in mode {mode}.")
            if tuple(self.innovations[mode].shape) != (
                horizon + 1,
                sample_count,
                dimension,
            ):
                raise ValueError(f"Innovation noise has the wrong shape in mode {mode}.")


@dataclass
class GaussianStepDiagnostics:
    mode: int
    time: int
    history_inverse: PSDDiagnostics | None
    conditional_covariance: PSDDiagnostics


@dataclass
class StateEvolutionResult:
    beta: Tensor
    planted: list[Tensor]
    states: list[list[Tensor]]
    fields: list[list[Tensor]]
    gaussian_history: list[list[Tensor]]
    overlaps: list[list[Tensor]]
    second_moments: list[dict[tuple[int, int], Tensor]]
    signal_maps: list[list[Tensor]]
    field_covariances: list[dict[tuple[int, int], Tensor]]
    average_jacobians: list[list[Tensor | None]]
    reactions: list[list[Tensor]]
    gaussian_diagnostics: list[GaussianStepDiagnostics]

    @property
    def M(self) -> list[list[Tensor]]:
        return self.overlaps

    @property
    def Q(self) -> list[dict[tuple[int, int], Tensor]]:
        return self.second_moments

    @property
    def Theta(self) -> list[list[Tensor]]:
        return self.signal_maps

    @property
    def K(self) -> list[dict[tuple[int, int], Tensor]]:
        return self.field_covariances

    @property
    def J(self) -> list[list[Tensor | None]]:
        return self.average_jacobians

    @property
    def Omega(self) -> list[list[Tensor]]:
        return self.reactions


def initialize_rows(
    planted: Tensor, noise: Tensor, initialization: InitializationConfig
) -> Tensor:
    if initialization.kind == "matched":
        if initialization.rho is None or not 0 <= initialization.rho <= 1:
            raise ValueError("Matched initialization requires rho in [0, 1].")
        rho = initialization.rho
        return rho * planted + math.sqrt(max(rho * (1.0 - rho), 0.0)) * noise
    if initialization.kind == "correlated_unit_variance":
        if initialization.rho is None or not 0 <= initialization.rho <= 1:
            raise ValueError(
                "Correlated unit-variance initialization requires rho in [0, 1]."
            )
        rho = initialization.rho
        return rho * planted + math.sqrt(max(1.0 - rho * rho, 0.0)) * noise
    if initialization.kind == "mismatched":
        if initialization.mixing is None or initialization.noise_scale is None:
            raise ValueError("Mismatched initialization requires mixing and noise_scale.")
        mixing = initialization.mixing.to(dtype=planted.dtype, device=planted.device)
        expected = (planted.shape[1], planted.shape[1])
        if tuple(mixing.shape) != expected:
            raise ValueError(f"Mixing has shape {tuple(mixing.shape)}; expected {expected}.")
        return planted @ mixing + initialization.noise_scale * noise
    raise ValueError(f"Unknown initialization kind: {initialization.kind}")


def _resolve_row_map(
    row_maps: nn.Module | Sequence[Sequence[nn.Module]],
    mode: int,
    time: int,
    order: int,
    horizon: int,
) -> nn.Module:
    if isinstance(row_maps, nn.Module):
        return row_maps
    if len(row_maps) != order or any(len(by_time) != horizon + 1 for by_time in row_maps):
        raise ValueError("row_maps must have shape [order][horizon + 1].")
    return row_maps[mode][time]


def _average_jacobian(
    row_map: nn.Module, field: Tensor, covariance: Tensor, method: str
) -> Tensor:
    average = getattr(row_map, "average_jacobian", None)
    if average is None:
        raise TypeError("Every row map must provide average_jacobian().")
    return average(field, covariance, method=method)


def sample_conditional_gaussian(
    history: Sequence[Tensor],
    covariance_blocks: dict[tuple[int, int], Tensor],
    time: int,
    innovation: Tensor,
    psd: PSDConfig,
) -> tuple[Tensor, PSDDiagnostics | None, PSDDiagnostics]:
    """Extend a Gaussian history using a fixed standard-normal innovation."""

    current_covariance = covariance_blocks[(time, time)]
    dimension = current_covariance.shape[0]
    history_diagnostics: PSDDiagnostics | None = None
    if time == 0:
        conditional_mean = torch.zeros_like(innovation)
        conditional_covariance = current_covariance
    else:
        past_covariance = torch.cat(
            [
                torch.cat(
                    [covariance_blocks[(left, right)] for right in range(time)],
                    dim=1,
                )
                for left in range(time)
            ],
            dim=0,
        )
        past_current = torch.cat(
            [covariance_blocks[(left, time)] for left in range(time)], dim=0
        )
        stacked_history = torch.cat(list(history), dim=1)
        inverse, history_diagnostics = symmetric_pinv(past_covariance, psd)
        regression = inverse @ past_current
        conditional_mean = stacked_history @ regression
        conditional_covariance = current_covariance - past_current.mT @ regression
    square_root, covariance_diagnostics = psd_sqrt(conditional_covariance, psd)
    if tuple(innovation.shape[1:]) != (dimension,):
        raise ValueError("Innovation has the wrong channel dimension.")
    current = conditional_mean + innovation @ square_root
    return current, history_diagnostics, covariance_diagnostics


def run_state_evolution(
    core: Tensor,
    initialization: InitializationConfig,
    row_maps: nn.Module | Sequence[Sequence[nn.Module]],
    noise: GaussianNoiseBank,
    config: StateEvolutionConfig,
) -> StateEvolutionResult:
    """Run the reparameterized augmented SE recursion at fixed Monte Carlo size."""

    order = core.ndim
    latent_dimensions = tuple(core.shape)
    if len(config.mode_sizes) != order:
        raise ValueError("mode_sizes and core order disagree.")
    noise.validate(latent_dimensions, config.horizon, config.sample_count)
    reference = noise.planted[0]
    if core.dtype != reference.dtype or core.device != reference.device:
        raise ValueError("core and noise bank must share dtype and device.")
    if core.device.type == "mps" and core.dtype == torch.float64:
        raise ValueError("MPS does not support float64; use float32 or CPU.")

    geometric_size = math.prod(config.mode_sizes) ** (1.0 / order)
    beta = torch.tensor(
        [geometric_size / (config.nu * size) for size in config.mode_sizes],
        dtype=core.dtype,
        device=core.device,
    )

    planted = list(noise.planted)
    states: list[list[Tensor]] = [
        [initialize_rows(planted[mode], noise.initial[mode], initialization)]
        for mode in range(order)
    ]
    fields: list[list[Tensor]] = [[] for _ in range(order)]
    gaussian_history: list[list[Tensor]] = [[] for _ in range(order)]
    overlaps: list[list[Tensor]] = [[] for _ in range(order)]
    second_moments: list[dict[tuple[int, int], Tensor]] = [
        {} for _ in range(order)
    ]
    signal_maps: list[list[Tensor]] = [[] for _ in range(order)]
    field_covariances: list[dict[tuple[int, int], Tensor]] = [
        {} for _ in range(order)
    ]
    average_jacobians: list[list[Tensor | None]] = [
        [None] for _ in range(order)
    ]
    diagnostics: list[GaussianStepDiagnostics] = []

    for time in range(config.horizon + 1):
        for mode in range(order):
            overlaps[mode].append(
                planted[mode].mT @ states[mode][time] / config.sample_count
            )
            for past in range(time + 1):
                block = (
                    states[mode][past].mT
                    @ states[mode][time]
                    / config.sample_count
                )
                second_moments[mode][(past, time)] = block
                second_moments[mode][(time, past)] = block.mT

        if config.force_m_equals_q:
            signal_arguments = [
                second_moments[mode][(time, time)] for mode in range(order)
            ]
        else:
            signal_arguments = [overlaps[mode][time] for mode in range(order)]

        for output_mode in range(order):
            signal_maps[output_mode].append(
                core_map(core, signal_arguments, output_mode, beta[output_mode])
            )
            for past in range(time + 1):
                covariance_arguments = [
                    second_moments[mode][(past, time)] for mode in range(order)
                ]
                block = core_map(
                    core, covariance_arguments, output_mode, beta[output_mode]
                )
                field_covariances[output_mode][(past, time)] = block
                field_covariances[output_mode][(time, past)] = block.mT

        for mode in range(order):
            current, inverse_diagnostics, covariance_diagnostics = (
                sample_conditional_gaussian(
                    gaussian_history[mode],
                    field_covariances[mode],
                    time,
                    noise.innovations[mode][time],
                    config.psd,
                )
            )
            gaussian_history[mode].append(current)
            field = planted[mode] @ signal_maps[mode][time] + current
            fields[mode].append(field)
            row_map = _resolve_row_map(
                row_maps, mode, time, order, config.horizon
            )
            next_state = row_map(field, field_covariances[mode][(time, time)])
            if tuple(next_state.shape) != (config.sample_count, latent_dimensions[mode]):
                raise ValueError(
                    f"Row map ({mode}, {time}) returned shape {tuple(next_state.shape)}."
                )
            states[mode].append(next_state)
            average_jacobians[mode].append(
                _average_jacobian(
                    row_map,
                    field,
                    field_covariances[mode][(time, time)],
                    config.jacobian_method,
                )
            )
            diagnostics.append(
                GaussianStepDiagnostics(
                    mode,
                    time,
                    inverse_diagnostics,
                    covariance_diagnostics,
                )
            )

    final_time = config.horizon + 1
    for mode in range(order):
        overlaps[mode].append(
            planted[mode].mT @ states[mode][final_time] / config.sample_count
        )
        for past in range(final_time + 1):
            block = (
                states[mode][past].mT
                @ states[mode][final_time]
                / config.sample_count
            )
            second_moments[mode][(past, final_time)] = block
            second_moments[mode][(final_time, past)] = block.mT

    reactions: list[list[Tensor]] = [[] for _ in range(order)]
    for time in range(config.horizon + 1):
        for output_mode in range(order):
            reaction = torch.zeros(
                (latent_dimensions[output_mode], latent_dimensions[output_mode]),
                dtype=core.dtype,
                device=core.device,
            )
            if time > 0:
                mixed_arguments = [
                    second_moments[input_mode][(time - 1, time)]
                    for input_mode in range(order)
                ]
                for input_mode in range(order):
                    if input_mode == output_mode:
                        continue
                    direction = average_jacobians[input_mode][time]
                    if direction is None:
                        raise RuntimeError("Missing average Jacobian for reaction.")
                    reaction = reaction + core_derivative(
                        core,
                        mixed_arguments,
                        output_mode,
                        input_mode,
                        direction,
                        beta[output_mode],
                    )
            reactions[output_mode].append(reaction)

    return StateEvolutionResult(
        beta=beta,
        planted=planted,
        states=states,
        fields=fields,
        gaussian_history=gaussian_history,
        overlaps=overlaps,
        second_moments=second_moments,
        signal_maps=signal_maps,
        field_covariances=field_covariances,
        average_jacobians=average_jacobians,
        reactions=reactions,
        gaussian_diagnostics=diagnostics,
    )
