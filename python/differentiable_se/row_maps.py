"""Frozen coupled row maps and row-convention Jacobians."""

from __future__ import annotations

from typing import Protocol

import torch
from torch import Tensor, nn
from torch.func import jacrev, vmap


class SupportsRowMap(Protocol):
    def __call__(self, rows: Tensor, covariance: Tensor | None = None) -> Tensor: ...


def average_row_jacobian_autograd(
    row_map: SupportsRowMap, rows: Tensor, covariance: Tensor | None = None
) -> Tensor:
    r"""Return :math:`E[J]` in the paper's row convention.

    PyTorch's Jacobian is indexed as ``[output, input]``. AMP row states obey
    ``delta_f = delta_b @ J``, so this routine transposes the sample-average
    autograd Jacobian before returning it.
    """

    def evaluate_one(row: Tensor) -> Tensor:
        return row_map(row.unsqueeze(0), covariance).squeeze(0)

    output_by_input = vmap(jacrev(evaluate_one))(rows)
    return output_by_input.mean(dim=0).mT


class FrozenCoupledTanhMap(nn.Module):
    """Fixed map a*tanh(bW), shared across all modes and iterations.

    The stored-coordinate round trip is retained to reproduce the original
    float64 evaluation arithmetic. Buffers are fixed; no optimizer is used.
    """

    weight_limit = 3.0
    minimum_amplitude = 0.05
    amplitude_range = 2.95

    def __init__(
        self,
        raw_weight: Tensor,
        raw_amplitude: float | Tensor,
    ) -> None:
        super().__init__()
        if tuple(raw_weight.shape) != (2, 2):
            raise ValueError("The frozen candidate family fixes a 2 x 2 weight matrix.")
        self.register_buffer("raw_weight", raw_weight.detach().clone())
        raw_amplitude_tensor = torch.as_tensor(
            raw_amplitude,
            dtype=raw_weight.dtype,
            device=raw_weight.device,
        )
        if raw_amplitude_tensor.numel() != 1:
            raise ValueError("raw_amplitude must be scalar.")
        self.register_buffer("raw_amplitude", raw_amplitude_tensor.reshape(()).detach().clone())

    @classmethod
    def from_deployed(
        cls,
        weight: Tensor,
        amplitude: float | Tensor,
        *,
        boundary_epsilon: float = 1e-12,
    ) -> "FrozenCoupledTanhMap":
        """Initialize raw parameters to reproduce one interior deployed map."""

        if tuple(weight.shape) != (2, 2):
            raise ValueError("The frozen candidate family fixes a 2 x 2 weight matrix.")
        if not 0 < boundary_epsilon < 0.5:
            raise ValueError("boundary_epsilon must lie in (0, 0.5).")
        scaled_weight = weight / cls.weight_limit
        if torch.any(scaled_weight.abs() >= 1):
            raise ValueError("Every deployed weight must lie strictly inside (-3, 3).")
        raw_weight = torch.atanh(scaled_weight)

        amplitude_tensor = torch.as_tensor(
            amplitude, dtype=weight.dtype, device=weight.device
        )
        scaled_amplitude = (
            amplitude_tensor - cls.minimum_amplitude
        ) / cls.amplitude_range
        if torch.any((scaled_amplitude <= 0) | (scaled_amplitude >= 1)):
            raise ValueError("Deployed amplitude must lie strictly inside (0.05, 3).")
        scaled_amplitude = torch.clamp(
            scaled_amplitude, boundary_epsilon, 1.0 - boundary_epsilon
        )
        raw_amplitude = torch.logit(scaled_amplitude)
        return cls(raw_weight, raw_amplitude)

    @property
    def weight(self) -> Tensor:
        return self.weight_limit * torch.tanh(self.raw_weight)

    @property
    def amplitude(self) -> Tensor:
        return self.minimum_amplitude + self.amplitude_range * torch.sigmoid(
            self.raw_amplitude
        )

    def forward(self, rows: Tensor, covariance: Tensor | None = None) -> Tensor:
        del covariance
        return self.amplitude * torch.tanh(rows @ self.weight)

    def average_jacobian(
        self,
        rows: Tensor,
        covariance: Tensor | None = None,
        *,
        method: str = "analytic",
    ) -> Tensor:
        if method == "autograd":
            return average_row_jacobian_autograd(self, rows, covariance)
        if method != "analytic":
            raise ValueError(f"Unknown Jacobian method: {method}")
        base = torch.tanh(rows @ self.weight)
        mean_slope = (self.amplitude * (1.0 - base.square())).mean(dim=0)
        return self.weight * mean_slope.unsqueeze(0)

    def deployed_parameters(self) -> dict[str, object]:
        """Return JSON-ready frozen parameters without autograd state."""

        return {
            "type": "tanh",
            "weight": self.weight.detach().cpu().tolist(),
            "amplitude": float(self.amplitude.detach().cpu()),
        }
