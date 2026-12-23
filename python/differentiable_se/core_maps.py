"""General-core covariance maps used by multilinear AMP state evolution."""

from __future__ import annotations

import string
from collections.abc import Sequence

import torch
from torch import Tensor


def make_mixed_core(
    order: int = 3,
    gamma: float = 0.7,
    *,
    dtype: torch.dtype = torch.float64,
    device: torch.device | str = "cpu",
) -> Tensor:
    """Return the fixed two-channel mixed core used by the MATLAB experiments."""

    if order < 3:
        raise ValueError("The mixed-core family requires order >= 3.")
    core = torch.zeros((2,) * order, dtype=dtype, device=device)
    core[(0,) * order] = 1.0
    core[(1,) * order] = 1.0
    for mode in range(order):
        index = [1] * order
        index[mode] = 0
        core[tuple(index)] = gamma
    return core


def _validate_map_inputs(
    core: Tensor, matrices: Sequence[Tensor], output_mode: int
) -> None:
    order = core.ndim
    if len(matrices) != order:
        raise ValueError(f"Expected {order} mode matrices, got {len(matrices)}.")
    if not 0 <= output_mode < order:
        raise IndexError(f"output_mode={output_mode} is outside [0, {order}).")
    if 2 * order > len(string.ascii_letters):
        raise ValueError("Dynamic einsum labels support at most 26 modes.")
    for mode, matrix in enumerate(matrices):
        expected = (core.shape[mode], core.shape[mode])
        if tuple(matrix.shape) != expected:
            raise ValueError(
                f"Mode {mode} matrix has shape {tuple(matrix.shape)}; "
                f"expected {expected}."
            )


def core_map(
    core: Tensor,
    matrices: Sequence[Tensor],
    output_mode: int,
    alpha: float | Tensor = 1.0,
) -> Tensor:
    r"""Evaluate the core-induced matrix map.

    This is the zero-based PyTorch counterpart of ``iclrexp.core_map``:

    .. math::
       \mathcal K_n(\{R_m\})_{a_n b_n}
       = \alpha \sum_{a_{-n},b_{-n}}
         \Gamma_a\Gamma_b\prod_{m\ne n}R_m(a_m,b_m).
    """

    _validate_map_inputs(core, matrices, output_mode)
    order = core.ndim
    labels = string.ascii_letters
    left = labels[:order]
    right = labels[order : 2 * order]
    terms = [left, right]
    operands: list[Tensor] = [core, core]
    for mode, matrix in enumerate(matrices):
        if mode == output_mode:
            continue
        terms.append(left[mode] + right[mode])
        operands.append(matrix)
    equation = ",".join(terms) + "->" + left[output_mode] + right[output_mode]
    return torch.as_tensor(alpha, dtype=core.dtype, device=core.device) * torch.einsum(
        equation, *operands
    )


def core_derivative(
    core: Tensor,
    matrices: Sequence[Tensor],
    output_mode: int,
    input_mode: int,
    direction: Tensor,
    alpha: float | Tensor = 1.0,
) -> Tensor:
    r"""Apply :math:`D_{R_{input}}\mathcal K_{output}` to ``direction``."""

    _validate_map_inputs(core, matrices, output_mode)
    if input_mode == output_mode:
        raise ValueError("The differentiated mode must differ from output_mode.")
    if not 0 <= input_mode < core.ndim:
        raise IndexError(f"input_mode={input_mode} is outside the core order.")
    expected = (core.shape[input_mode], core.shape[input_mode])
    if tuple(direction.shape) != expected:
        raise ValueError(
            f"Direction has shape {tuple(direction.shape)}; expected {expected}."
        )
    differentiated_arguments = list(matrices)
    differentiated_arguments[input_mode] = direction
    return core_map(core, differentiated_arguments, output_mode, alpha)
