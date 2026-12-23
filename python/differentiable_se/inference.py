"""Forward-only scoring of the paper's frozen candidate maps."""
from __future__ import annotations

import statistics
import time
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

import torch
from torch import Tensor

from .core_maps import make_mixed_core
from .linalg import PSDConfig
from .row_maps import FrozenCoupledTanhMap
from .objectives import normalized_latent_mse
from .state_evolution import (
    GaussianNoiseBank, InitializationConfig, StateEvolutionConfig, run_state_evolution,
)


@dataclass(frozen=True)
class AMPModelSpec:
    mode_sizes: tuple[int, int, int]
    nu: float
    gamma: float
    horizon: int
    initialization_mix: tuple[tuple[float, float], tuple[float, float]]
    initialization_noise_scale: float


@dataclass(frozen=True)
class SEEvaluationSpec:
    sample_count: int
    psd: PSDConfig
    device: str = "cpu"
    dtype: str = "float64"

    def __post_init__(self) -> None:
        if self.sample_count <= 0:
            raise ValueError("SE sample_count must be positive.")
        if self.dtype != "float64" or self.device != "cpu":
            raise ValueError("The reported SE scoring uses CPU float64.")


def load_se_specs(config: dict[str, Any], sample_count: int) -> tuple[AMPModelSpec, SEEvaluationSpec]:
    data = config["model"]
    model = AMPModelSpec(
        mode_sizes=tuple(int(value) for value in data["mode_sizes_for_se"]),
        nu=float(data["nu"]), gamma=float(data["gamma"]), horizon=int(data["horizon"]),
        initialization_mix=tuple(tuple(float(value) for value in row)
                                 for row in data["initialization_mix"]),
        initialization_noise_scale=float(data["initialization_noise_scale"]),
    )
    numerical = config["evaluation"]
    evaluation = SEEvaluationSpec(
        sample_count=int(sample_count), psd=PSDConfig(**numerical["psd"]),
        device=str(numerical["device"]), dtype=str(numerical["dtype"]),
    )
    return model, evaluation


def deployed_map(
    parameters: dict[str, object], *, dtype: torch.dtype, device: torch.device
) -> FrozenCoupledTanhMap:
    weight = torch.tensor(parameters["weight"], dtype=dtype, device=device)
    amplitude = float(parameters["amplitude"])
    return FrozenCoupledTanhMap.from_deployed(weight, amplitude)

def initialization_config(
    model: AMPModelSpec, *, dtype: torch.dtype, device: torch.device
) -> InitializationConfig:
    return InitializationConfig(
        kind="mismatched",
        mixing=torch.tensor(
            model.initialization_mix, dtype=dtype, device=device
        ),
        noise_scale=model.initialization_noise_scale,
    )

def state_evolution_config(
    model: AMPModelSpec, sample_count: int, psd: PSDConfig
) -> StateEvolutionConfig:
    return StateEvolutionConfig(
        mode_sizes=model.mode_sizes,
        nu=model.nu,
        horizon=model.horizon,
        sample_count=sample_count,
        psd=psd,
        jacobian_method="analytic",
    )

def _se_loss(
    core: Tensor,
    initialization: InitializationConfig,
    row_map: FrozenCoupledTanhMap,
    noise: GaussianNoiseBank,
    config: StateEvolutionConfig,
) -> tuple[Tensor, dict[str, object]]:
    result = run_state_evolution(core, initialization, row_map, noise, config)
    loss = normalized_latent_mse(
        [states[-1] for states in result.states], result.planted
    )
    diagnostics = {
        "conditional_clipped_eigenvalue_count": sum(
            int(step.conditional_covariance.clipped_eigenvalue_count.detach().cpu())
            for step in result.gaussian_diagnostics
        ),
        "history_pinv_dropped_eigenvalue_count": sum(
            int(step.history_inverse.clipped_eigenvalue_count.detach().cpu())
            for step in result.gaussian_diagnostics
            if step.history_inverse is not None
        ),
        "minimum_conditional_eigenvalue_before_clipping": min(
            float(
                step.conditional_covariance.minimum_eigenvalue_before_clipping
                .detach()
                .cpu()
            )
            for step in result.gaussian_diagnostics
        ),
        "eigendecomposition_devices": sorted(
            {
                step.conditional_covariance.eig_device
                for step in result.gaussian_diagnostics
            }
        ),
    }
    return loss, diagnostics

def evaluate_map_se(
    model: AMPModelSpec,
    evaluation: SEEvaluationSpec,
    row_map: FrozenCoupledTanhMap,
    seeds: Sequence[int],
    *,
    sample_count: int | None = None,
) -> dict[str, object]:
    """Evaluate frozen weights on independent Monte Carlo SE draws."""

    if not seeds:
        raise ValueError("At least one validation seed is required.")
    dtype = torch.float64
    device = torch.device(evaluation.device)
    count = evaluation.sample_count if sample_count is None else sample_count
    core = make_mixed_core(3, model.gamma, dtype=dtype, device=device)
    initialization = initialization_config(model, dtype=dtype, device=device)
    se_config = state_evolution_config(model, count, evaluation.psd)
    losses: list[float] = []
    seed_rows: list[dict[str, object]] = []
    start = time.perf_counter()
    row_map.eval()
    with torch.no_grad():
        for seed in seeds:
            noise = GaussianNoiseBank.generate(
                core.shape,
                model.horizon,
                count,
                int(seed),
                dtype=dtype,
                device=device,
            )
            loss, diagnostics = _se_loss(
                core, initialization, row_map, noise, se_config
            )
            value = float(loss.detach().cpu())
            losses.append(value)
            seed_rows.append({"seed": int(seed), "loss": value, **diagnostics})
    elapsed = time.perf_counter() - start
    return {
        "sample_count_per_mode": count,
        "seeds": [int(seed) for seed in seeds],
        "loss_by_seed": seed_rows,
        "loss_mean": statistics.fmean(losses),
        "loss_standard_deviation": (
            statistics.stdev(losses) if len(losses) > 1 else 0.0
        ),
        "wall_seconds": elapsed,
    }
