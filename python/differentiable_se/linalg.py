"""Differentiable symmetric linear algebra with explicit PSD policy."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

import torch
from torch import Tensor


EigDevice = Literal["auto", "same", "cpu"]


@dataclass(frozen=True)
class PSDConfig:
    """Numerical policy for Gaussian-history covariance operations.

    ``jitter`` is added before every eigendecomposition. Eigenvalues of a
    conditional covariance are then clipped to ``eigenvalue_floor``. For a
    history pseudoinverse, eigenvalues at or below ``pinv_threshold`` are set
    to zero. Setting all three values to zero except ``pinv_threshold=1e-10``
    reproduces the MATLAB parity fixture.
    """

    jitter: float = 1e-8
    eigenvalue_floor: float = 0.0
    pinv_threshold: float = 1e-10
    eig_device: EigDevice = "auto"

    def __post_init__(self) -> None:
        if self.jitter < 0:
            raise ValueError("jitter must be nonnegative.")
        if self.eigenvalue_floor < 0:
            raise ValueError("eigenvalue_floor must be nonnegative.")
        if self.pinv_threshold < 0:
            raise ValueError("pinv_threshold must be nonnegative.")
        if self.eig_device not in {"auto", "same", "cpu"}:
            raise ValueError(f"Unknown eig_device: {self.eig_device}")


@dataclass
class PSDDiagnostics:
    """Tensor-valued diagnostics retained without breaking autograd."""

    minimum_eigenvalue_before_clipping: Tensor
    minimum_eigenvalue_after_clipping: Tensor
    clipped_eigenvalue_count: Tensor
    jitter: float
    eig_device: str


def symmetrize(matrix: Tensor) -> Tensor:
    if matrix.ndim != 2 or matrix.shape[0] != matrix.shape[1]:
        raise ValueError("Expected one square matrix.")
    return 0.5 * (matrix + matrix.mT)


def _eigh(matrix: Tensor, config: PSDConfig) -> tuple[Tensor, Tensor, str]:
    original_device = matrix.device
    use_cpu = config.eig_device == "cpu" or (
        config.eig_device == "auto" and original_device.type == "mps"
    )
    work = matrix.to("cpu") if use_cpu else matrix
    values, vectors = torch.linalg.eigh(work)
    if use_cpu:
        values = values.to(original_device)
        vectors = vectors.to(original_device)
    return values, vectors, "cpu" if use_cpu else original_device.type


def _with_jitter(matrix: Tensor, jitter: float) -> Tensor:
    if jitter == 0:
        return matrix
    identity = torch.eye(matrix.shape[0], dtype=matrix.dtype, device=matrix.device)
    return matrix + jitter * identity


def psd_sqrt(matrix: Tensor, config: PSDConfig) -> tuple[Tensor, PSDDiagnostics]:
    """Return a symmetric PSD square root using configured eigenvalue clipping."""

    stabilized = _with_jitter(symmetrize(matrix), config.jitter)
    values, vectors, eig_device = _eigh(stabilized, config)
    clipped = torch.clamp(values, min=config.eigenvalue_floor)
    root = (vectors * torch.sqrt(clipped).unsqueeze(0)) @ vectors.mT
    diagnostics = PSDDiagnostics(
        minimum_eigenvalue_before_clipping=values.min(),
        minimum_eigenvalue_after_clipping=clipped.min(),
        clipped_eigenvalue_count=(values < config.eigenvalue_floor).sum(),
        jitter=config.jitter,
        eig_device=eig_device,
    )
    return root, diagnostics


def symmetric_pinv(
    matrix: Tensor, config: PSDConfig
) -> tuple[Tensor, PSDDiagnostics]:
    """Return the configured spectral pseudoinverse of a symmetric matrix."""

    stabilized = _with_jitter(symmetrize(matrix), config.jitter)
    values, vectors, eig_device = _eigh(stabilized, config)
    keep = values > config.pinv_threshold
    inverse_values = torch.where(keep, values.reciprocal(), torch.zeros_like(values))
    inverse = (vectors * inverse_values.unsqueeze(0)) @ vectors.mT
    retained = torch.where(keep, values, torch.zeros_like(values))
    diagnostics = PSDDiagnostics(
        minimum_eigenvalue_before_clipping=values.min(),
        minimum_eigenvalue_after_clipping=retained.min(),
        clipped_eigenvalue_count=(~keep).sum(),
        jitter=config.jitter,
        eig_device=eig_device,
    )
    return inverse, diagnostics
