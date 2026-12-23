"""Factor-MSE normalization for the reported frozen-map experiment."""

from __future__ import annotations

from collections.abc import Sequence

from torch import Tensor


def normalized_latent_mse(
    estimates: Sequence[Tensor], planted: Sequence[Tensor]
) -> Tensor:
    r"""Return the final normalized row-wise latent MSE.

    This implements

    .. math::
       \frac{1}{\sum_n d_n}\sum_n
       \mathbb E\|X_n-A_n\|_2^2,

    allowing different row counts across finite modes.
    """

    if len(estimates) == 0 or len(estimates) != len(planted):
        raise ValueError("estimates and planted must have the same nonzero order.")
    total_dimension = 0
    total = None
    for mode, (estimate, truth) in enumerate(zip(estimates, planted, strict=True)):
        if estimate.ndim != 2 or tuple(estimate.shape) != tuple(truth.shape):
            raise ValueError(f"Mode {mode} estimate and truth shapes disagree.")
        total_dimension += estimate.shape[1]
        contribution = (estimate - truth).square().sum(dim=1).mean()
        total = contribution if total is None else total + contribution
    if total is None or total_dimension <= 0:
        raise RuntimeError("Unable to form normalized latent MSE.")
    return total / total_dimension
