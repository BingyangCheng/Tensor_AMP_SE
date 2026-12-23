#!/usr/bin/env python3
"""Plot Figures 1 and 3–12 from simulation outputs. Figure 2 has a separate script."""

from __future__ import annotations

import argparse
import csv
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Iterable, Sequence

import matplotlib as mpl

mpl.use("Agg")

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.font_manager import fontManager
from matplotlib.lines import Line2D
from matplotlib.ticker import MaxNLocator
from finite_size import load_finite_size
from summarize_comparisons import equal_energy


PYTHON_ROOT = Path(__file__).resolve().parent
EXPERIMENT_ROOT = PYTHON_ROOT.parent
TABLE_ROOT = EXPERIMENT_ROOT / "results" / "tables"
RAW_ROOT = EXPERIMENT_ROOT / "results" / "raw"
FIGURE_ROOT = EXPERIMENT_ROOT / "results" / "figures"


# Colorblind-safe, print-aware palette.  Line styles and markers carry the
# same distinctions, so color is never the sole encoding.
BLUE = "#0F4D92"
BLUE_LIGHT = "#3775BA"
TEAL = "#42949E"
GREEN = "#5B9E55"
RED = "#B64342"
VIOLET = "#8A5A9E"
CHARCOAL = "#424242"
MID_GRAY = "#777777"
LIGHT_GRAY = "#D9D9D9"

VARIANT_STYLE = {
    "mixed": dict(color=BLUE, marker="o", linestyle="-"),
    "current": dict(color=RED, marker="s", linestyle="--"),
    "diagonal": dict(color=VIOLET, marker="D", linestyle="-."),
    "none": dict(color=MID_GRAY, marker="^", linestyle=":"),
}
VARIANT_LABEL = {
    "mixed": "Mixed-time",
    "current": "Current-current",
    "diagonal": "Diagonal",
    "none": "None",
}


def configure_matplotlib() -> None:
    if not any(font.name == "Arial" for font in fontManager.ttflist):
        fallback = {"font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans"}
    else:
        fallback = {}
    mpl.rcParams.update(
        {
            "font.family": "Arial",
            "font.sans-serif": ["Arial"],
            "mathtext.fontset": "custom",
            "mathtext.rm": "Arial",
            "mathtext.it": "Arial:italic",
            "mathtext.bf": "Arial:bold",
            "mathtext.bfit": "Arial:bold:italic",
            "mathtext.sf": "Arial",
            "mathtext.tt": "Arial",
            "mathtext.cal": "Arial",
            "mathtext.fallback": "stix",
            "font.size": 8.4,
            "axes.titlesize": 8.7,
            "axes.titleweight": "semibold",
            "axes.labelsize": 8.2,
            "axes.linewidth": 0.9,
            "axes.edgecolor": CHARCOAL,
            "xtick.labelsize": 7.7,
            "ytick.labelsize": 7.7,
            "xtick.direction": "out",
            "ytick.direction": "out",
            "xtick.major.width": 0.8,
            "ytick.major.width": 0.8,
            "xtick.minor.width": 0.55,
            "ytick.minor.width": 0.55,
            "legend.fontsize": 7.2,
            "legend.frameon": False,
            "lines.linewidth": 1.65,
            "lines.markersize": 4.2,
            "errorbar.capsize": 2.3,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "savefig.facecolor": "white",
            "savefig.edgecolor": "none",
            "figure.facecolor": "white",
            **fallback,
        }
    )


def style_axis(ax: mpl.axes.Axes, *, grid: str | None = "y") -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.tick_params(top=False, right=False)
    ax.set_axisbelow(True)
    if grid == "y":
        ax.grid(axis="y", color=LIGHT_GRAY, linewidth=0.55, alpha=0.7)
    elif grid == "both":
        ax.grid(color=LIGHT_GRAY, linewidth=0.5, alpha=0.62)


def style_log_axis(ax: mpl.axes.Axes, *, minor_grid: bool = True) -> None:
    style_axis(ax, grid=None)
    ax.grid(which="major", color=LIGHT_GRAY, linewidth=0.55, alpha=0.75)
    if minor_grid:
        ax.grid(
            which="minor", color=LIGHT_GRAY, linewidth=0.35,
            linestyle=":", alpha=0.35,
        )


def save_pair(fig: mpl.figure.Figure, stem: str) -> None:
    FIGURE_ROOT.mkdir(parents=True, exist_ok=True)
    fig.savefig(
        FIGURE_ROOT / f"{stem}.pdf",
        bbox_inches="tight",
        pad_inches=0.025,
    )
    fig.savefig(
        FIGURE_ROOT / f"{stem}.png",
        dpi=300,
        bbox_inches="tight",
        pad_inches=0.025,
    )
    plt.close(fig)


def read_csv(name: str) -> list[dict[str, str]]:
    with (TABLE_ROOT / name).open(newline="", encoding="utf-8") as handle:
        return list(csv.DictReader(handle))


def number(row: dict[str, str], field: str) -> float:
    return float(row[field])


def mean_and_se(values: Sequence[float]) -> tuple[float, float]:
    data = np.asarray(values, dtype=float)
    if data.size == 0:
        raise ValueError("Cannot summarize an empty sample.")
    standard_error = 0.0 if data.size == 1 else float(
        np.std(data, ddof=1) / math.sqrt(data.size)
    )
    return float(np.mean(data)), standard_error


def grouped_mean_se(
    rows: Iterable[dict[str, str]],
    level_field: str,
    value_field: str,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    grouped: dict[float, list[float]] = defaultdict(list)
    for row in rows:
        grouped[number(row, level_field)].append(number(row, value_field))
    levels = np.asarray(sorted(grouped), dtype=float)
    summaries = [mean_and_se(grouped[level]) for level in levels]
    return (
        levels,
        np.asarray([item[0] for item in summaries]),
        np.asarray([item[1] for item in summaries]),
    )


def grouped_seed_mean_se(
    rows: Iterable[dict[str, str]],
    level_field: str,
    value_field: str,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    grouped: dict[float, dict[int, list[float]]] = defaultdict(
        lambda: defaultdict(list)
    )
    for row in rows:
        grouped[number(row, level_field)][int(number(row, "seed"))].append(
            number(row, value_field)
        )
    levels = np.asarray(sorted(grouped), dtype=float)
    summaries: list[tuple[float, float]] = []
    for level in levels:
        seed_means = [np.mean(values) for values in grouped[level].values()]
        summaries.append(mean_and_se(seed_means))
    return (
        levels,
        np.asarray([item[0] for item in summaries]),
        np.asarray([item[1] for item in summaries]),
    )


def errorbar(
    ax: mpl.axes.Axes,
    x: Sequence[float],
    y: Sequence[float],
    yerr: Sequence[float],
    *,
    color: str,
    marker: str,
    linestyle: str = "-",
    label: str | None = None,
    open_marker: bool = False,
    linewidth: float = 1.65,
) -> None:
    ax.errorbar(
        x,
        y,
        yerr=yerr,
        color=color,
        marker=marker,
        linestyle=linestyle,
        linewidth=linewidth,
        elinewidth=1.0,
        capthick=0.9,
        markerfacecolor="white" if open_marker else color,
        markeredgecolor=color,
        markeredgewidth=0.9,
        label=label,
        zorder=3,
    )


def main_trajectory() -> tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    float,
]:
    data = load_finite_size(RAW_ROOT, "amp_K", "amp_Omega", "se_K", "se_Omega")
    gammas = data["gammas"]
    gamma_index = int(np.argmin(np.abs(gammas - 0.7)))
    size_index = len(data["dimension_sets"]) - 1
    seed_count = len(data["seeds"])
    block = (gamma_index, size_index)
    times = np.arange(data["se_K"].shape[3])
    # Mode 1, entry (1, 2) of each same-time covariance and reaction.
    empirical_k = data["amp_K"][block][:, 0, :, :, 0, 1].diagonal(axis1=1, axis2=2)
    empirical_omega = data["amp_Omega"][block][:, 0, :, 0, 1]
    se_k = data["se_K"][block][0, :, :, 0, 1].diagonal()
    se_omega = data["se_Omega"][block][0, :, 0, 1]
    return (
        times,
        np.mean(empirical_k, axis=0),
        np.std(empirical_k, axis=0, ddof=1) / math.sqrt(seed_count),
        se_k,
        np.mean(empirical_omega, axis=0),
        np.std(empirical_omega, axis=0, ddof=1) / math.sqrt(seed_count),
        se_omega,
        float(gammas[gamma_index]),
    )


def plot_core_validation_main() -> None:
    """Combine the main-text SE trajectory and finite-size diagnostics."""
    finite_rows = read_csv("finite_size_pooled_paper.csv")
    (
        times,
        k_mean,
        k_se,
        se_k,
        omega_mean,
        omega_se,
        se_omega,
        gamma,
    ) = main_trajectory()

    fig, axes = plt.subplots(
        1,
        2,
        figsize=(5.5, 2.6),
        gridspec_kw={
            "width_ratios": [1.08, 1.0],
            "wspace": 0.43,
        },
    )

    ax = axes[0]
    errorbar(
        ax,
        times,
        k_mean,
        k_se,
        color=BLUE,
        marker="o",
        label=r"Emp. $K$",
        linestyle="none",
    )
    ax.plot(
        times,
        se_k,
        color=BLUE,
        linestyle="-",
        label=r"SE $K$",
    )
    errorbar(
        ax,
        times,
        omega_mean,
        omega_se,
        color=TEAL,
        marker="s",
        label=r"Emp. $\Omega$",
        linestyle="none",
    )
    ax.plot(
        times,
        se_omega,
        color=TEAL,
        linestyle="-",
        label=r"SE $\Omega$",
    )
    ax.set_xlabel(r"Iteration $t$")
    ax.set_ylabel("Off-diagonal entry (1,2)")
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.legend(
        loc="upper right",
        ncol=2,
        fontsize=7.2,
        columnspacing=0.55,
        handlelength=1.55,
        handletextpad=0.45,
        labelspacing=0.35,
    )
    style_axis(ax)

    ax = axes[1]
    gammas = sorted({number(row, "gamma") for row in finite_rows})
    styles = [
        dict(color=BLUE, marker="o", linestyle="-"),
        dict(color=TEAL, marker="s", linestyle="--"),
        dict(color=RED, marker="D", linestyle="-."),
    ]
    for mixing, line_style in zip(gammas, styles):
        selected = [
            row for row in finite_rows if number(row, "gamma") == mixing
        ]
        x, y, yerr = grouped_mean_se(
            selected, "geometric_size", "pooled_overlap_error"
        )
        errorbar(
            ax,
            x,
            y,
            yerr,
            label=rf"$\gamma={mixing:.1f}$",
            **line_style,
        )
    ax.set_xlabel(r"Reference ambient size $I$")
    ax.set_ylabel("Pooled relative Frobenius error")
    ax.legend(
        loc="upper right",
        fontsize=7.2,
        handlelength=1.55,
        handletextpad=0.45,
        labelspacing=0.25,
    )
    style_axis(ax)

    fig.subplots_adjust(left=0.10, right=0.99, bottom=0.19, top=0.98)
    save_pair(fig, "core_validation_main_paper")


def plot_equal_energy() -> None:
    """Figure 6. The same seeds determine both panels and all three curves."""
    rows = equal_energy(TABLE_ROOT)
    fig, axes = plt.subplots(1, 2, figsize=(6.6, 2.55), sharex=True, sharey=True)
    for gamma, color, marker, line in (
        (0.2, BLUE, "o", "-"), (0.7, TEAL, "s", "--"), (1.0, RED, "D", "-.")
    ):
        group = [r for r in rows if r["gamma"] == gamma]
        for ax, key in zip(axes, ("original", "equal")):
            errorbar(ax, [r["I"] for r in group], [r[key + "_mean"] for r in group],
                     [r[key + "_se"] for r in group], color=color, marker=marker,
                     linestyle=line, label=rf"$\gamma={gamma:g}$")
    axes[0].set_ylabel("Pooled relative Frobenius error")
    for ax, label in zip(axes, ("original core", "equal-energy core")):
        ax.set_xlabel(f"Reference size $I$  ({label})")
        style_axis(ax)
    axes[1].legend(loc="upper right")
    fig.tight_layout()
    FIGURE_ROOT.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIGURE_ROOT / "equal_energy_comparison.pdf")
    fig.savefig(FIGURE_ROOT / "equal_energy_comparison.png", dpi=300)
    plt.close(fig)


def plot_reaction_substitutes_appendix() -> None:
    """Place the reaction-substitute ablation in the appendix."""
    reaction = read_csv("reaction_paper.csv")
    maximum_size = max(int(number(row, "size_index")) for row in reaction)

    fig, ax = plt.subplots(figsize=(3.75, 2.55))
    for variant in ("mixed", "current", "diagonal", "none"):
        selected = [
            row
            for row in reaction
            if row["variant"] == variant
            and number(row, "time") > 0
            and int(number(row, "size_index")) == maximum_size
        ]
        x, y, yerr = grouped_seed_mean_se(
            selected, "time", "normalized_field_law_error"
        )
        errorbar(
            ax,
            x,
            y,
            yerr,
            label=VARIANT_LABEL[variant],
            **VARIANT_STYLE[variant],
        )
    ax.set_xlabel(r"Iteration $t$")
    ax.set_ylabel("Residual-moment RMS")
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.legend(
        loc="upper left",
        ncol=2,
        columnspacing=0.8,
        handlelength=1.8,
    )
    style_axis(ax)

    fig.subplots_adjust(left=0.16, right=0.99, bottom=0.19, top=0.88)
    save_pair(fig, "reaction_substitutes_appendix_paper")


def selection_panel_data(tag: str) -> tuple[np.ndarray, list[dict[str, object]]]:
    """Use mean independent MC scores, aligned by candidate name, to select."""
    export = json.loads(
        (PYTHON_ROOT / "exports" / f"frozen_map_deployment_{tag}.json").read_text()
    )
    maps = export["maps"]
    names = [row["name"] for row in maps]
    scores = np.asarray([row["surrogate_validation"]["loss_mean"] for row in maps])
    for row, score in zip(maps, scores):
        seed_scores = [x["loss"] for x in row["surrogate_validation"]["loss_by_seed"]]
        np.testing.assert_allclose(score, np.mean(seed_scores), rtol=1e-12)
    chosen = int(np.argmin(scores))
    rows = read_csv(f"frozen_map_summary_{tag}.csv")
    settings = []
    for size in sorted({int(row["size_index"]) for row in rows}):
        indexed = {row["map_name"]: row for row in rows if int(row["size_index"]) == size}
        if set(indexed) != set(names):
            raise ValueError("Incomplete candidate panel in finite-system summary")
        losses = np.asarray([number(indexed[name], "final_normalized_latent_mse_mean") for name in names])
        best = float(losses.min())
        selected = float(losses[chosen])
        example = indexed[names[0]]
        settings.append(dict(
            tag=tag, size_index=size, losses=losses,
            dimensions=tuple(int(example[f"i{k}"]) for k in (1, 2, 3)),
            chosen_index=chosen, chosen_name=names[chosen],
            selected_loss=selected, best_loss=best,
            rank=int(1 + np.sum(losses < selected)),
            regret_percent=100 * (selected - best) / best,
        ))
    return scores, settings


def plot_surrogate_ranking_selection_main() -> None:
    """Show calibration and compare selected losses with the best in family."""
    model = json.loads((PYTHON_ROOT / "configs" / "surrogate_model.json").read_text())["model"]
    mixing = np.asarray(model["initialization_mix"])
    initial_loss = float(np.sum((mixing - np.eye(mixing.shape[0]))**2) / mixing.shape[0]
                         + model["initialization_noise_scale"]**2)
    scores, base = selection_panel_data("surrogate_ranking")
    _, other = selection_panel_data("surrogate_ranking_nu06")
    fig, axes = plt.subplots(1, 2, figsize=(5.5, 2.55), gridspec_kw={"wspace": .43})
    colors, markers = [BLUE, TEAL, RED], ["o", "s", "^"]
    ax = axes[0]
    upper = max(float(scores.max()), *(float(s["losses"].max()) for s in base)) + .15
    ax.plot([.45, upper], [.45, upper], "--", color=MID_GRAY, linewidth=1)
    for s, color, marker, size_label in zip(base, colors, markers, ("S", "M", "L")):
        ax.scatter(scores, s["losses"], s=12, c=color, marker=marker, alpha=.65,
                   edgecolors="none", label=size_label)
        ax.scatter(scores[s["chosen_index"]], s["selected_loss"], s=78, marker="*",
                   facecolors=color, edgecolors="black", linewidths=.6, zorder=6)
    ax.set(xlim=(.45, upper), ylim=(.45, upper), xlabel="Monte Carlo SE MSE",
           ylabel="Mean finite-system MSE")
    ax.legend(loc="upper left", title=r"$\nu=0.5$: size", fontsize=7.5, title_fontsize=8,
              handletextpad=.3, labelspacing=.25)
    style_axis(ax)
    ax = axes[1]
    all_settings = base + other
    for x, s in enumerate(all_settings):
        color = BLUE if x < 3 else TEAL
        ax.plot([x-.09, x+.09], [s["best_loss"], s["selected_loss"]], color=color, lw=1)
        ax.scatter(x-.09, s["best_loss"], marker="o", s=27, facecolors="white",
                   edgecolors=color, linewidths=1, zorder=4)
        ax.scatter(x+.09, s["selected_loss"], marker="*", s=67, c=color,
                   edgecolors="black", linewidths=.5, zorder=5)
    ax.axvline(2.5, color=LIGHT_GRAY, lw=.6)
    loss_min = min(float(s["best_loss"]) for s in all_settings)
    loss_max = max(float(s["selected_loss"]) for s in all_settings)
    loss_span = max(loss_max - loss_min, .01)
    ax.set(xticks=range(6), xticklabels=["S", "M", "L"]*2,
           xlim=(-.5,5.5), ylim=(loss_min-.15*loss_span, loss_max+.45*loss_span),
           ylabel="Mean finite-system MSE")
    ax.text(1, -.16, r"$\nu=0.5$", transform=ax.get_xaxis_transform(), ha="center", fontsize=8)
    ax.text(4, -.16, r"$\nu=0.6$", transform=ax.get_xaxis_transform(), ha="center", fontsize=8)
    ax.legend(handles=[
        Line2D([],[],marker="*",color=CHARCOAL,linestyle="none",markersize=8,label="MC-SE choice"),
        Line2D([],[],marker="o",color=CHARCOAL,markerfacecolor="white",linestyle="none",
               markersize=5,label="Best in family")], loc="upper center", fontsize=7.3,
               labelspacing=.3, borderaxespad=.1)
    style_axis(ax, grid=None)
    fig.subplots_adjust(left=.09, right=.99, top=.97, bottom=.21)
    save_pair(fig, "surrogate_selection_main")
    # Retain the exact quantities used in the figure for reproducibility.
    fields = ["tag","size_index","chosen_name","selected_loss","best_loss","rank",
              "regret_percent","initial_population_loss","zero_population_loss"]
    with (TABLE_ROOT / "surrogate_selection_baselines.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        for row in all_settings:
            writer.writerow({**{k:row[k] for k in fields[:-2]},
                             "initial_population_loss":initial_loss,"zero_population_loss":1.0})


def plot_reaction_factorization() -> None:
    """Replot reaction-only timings, without changing the benchmark scope."""
    rows = read_csv("reaction_factorization_summary_reaction_factorization_confirmatory.csv")
    rows.sort(key=lambda row: number(row, "geometric_size"))
    x = [number(row, "geometric_size") for row in rows]
    fig, axes = plt.subplots(1,2,figsize=(5.5,2.55),gridspec_kw={"wspace":.40})
    for prefix, label, color, marker in (
        ("direct", "Row-explicit", BLUE, "o"),
        ("factorized", "Factorized", TEAL, "s"),
    ):
        errorbar(axes[0], x, [number(row,f"mean_{prefix}_seconds") for row in rows],
                 [number(row,f"se_{prefix}_seconds") for row in rows],
                 color=color, marker=marker, label=label,
                 linestyle="-" if prefix == "direct" else "--")
    axes[0].set_yscale("log")
    axes[0].set_ylabel("Reaction-only time (s)")
    axes[0].legend(loc="upper left", fontsize=7.6)
    errorbar(axes[1], x, [number(row,"mean_speedup") for row in rows],
             [number(row,"se_speedup") for row in rows], color=BLUE, marker="o")
    axes[1].set_ylabel(r"Reaction-only speedup ($\times$)")
    for ax in axes:
        ax.set_xlabel(r"Reference ambient size $I$")
        style_axis(ax)
    fig.subplots_adjust(left=.10,right=.99,bottom=.19,top=.98)
    save_pair(fig,"reaction_factorization_reaction_factorization_confirmatory")


def plot_theory_core_appendix() -> None:
    augmented = read_csv("separation_pooled_paper.csv")
    reaction = read_csv("reaction_paper.csv")

    fig, axes = plt.subplots(
        1,
        2,
        figsize=(6.45, 2.55),
        gridspec_kw={"wspace": 0.28},
    )
    ax = axes[0]
    x, y, yerr = grouped_seed_mean_se(augmented, "time", "full_error")
    errorbar(
        ax,
        x,
        y,
        yerr,
        color=BLUE,
        marker="o",
        label="SE",
    )
    x, y, yerr = grouped_seed_mean_se(augmented, "time", "reduced_error")
    errorbar(
        ax,
        x,
        y,
        yerr,
        color=RED,
        marker="s",
        linestyle="--",
        label=r"Forced $M=Q$",
        open_marker=True,
    )
    ax.set_xlabel(r"Iteration $t$")
    ax.set_ylabel("Trajectory-scaled Frobenius error")
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.legend(loc="upper left")
    style_axis(ax)

    ax = axes[1]
    fields = [
        "normalized_residual_mean",
        "normalized_residual_planted_cross",
        "normalized_residual_covariance_error",
        "normalized_residual_cross_covariance_error",
    ]
    maximum_size = max(int(number(row, "size_index")) for row in reaction)
    variants = ("mixed", "current", "diagonal", "none")
    component_means = np.empty((len(variants), len(fields)))
    for variant_index, variant in enumerate(variants):
        selected = [
            row
            for row in reaction
            if row["variant"] == variant
            and number(row, "time") > 0
            and int(number(row, "size_index")) == maximum_size
        ]
        component_means[variant_index] = [
            np.mean([number(row, field) for row in selected]) for field in fields
        ]
    positions = np.arange(len(fields))
    width = 0.19
    hatches = [None, "///", "..", "xx"]
    for variant_index, variant in enumerate(variants):
        style = VARIANT_STYLE[variant]
        ax.bar(
            positions + (variant_index - 1.5) * width,
            component_means[variant_index],
            width,
            color=style["color"],
            edgecolor="white" if hatches[variant_index] is None else CHARCOAL,
            linewidth=0.45,
            hatch=hatches[variant_index],
            label=VARIANT_LABEL[variant],
            zorder=3,
        )
    ax.set_xticks(positions, ["Mean", "Planted\ncross", "Current $K$", "Lag $K$"])
    ax.set_ylabel("Normalized component error")
    ax.legend(loc="upper left", ncol=2, columnspacing=0.8, handlelength=1.5)
    style_axis(ax)

    fig.subplots_adjust(left=0.075, right=0.995, bottom=0.20, top=0.88)
    save_pair(fig, "theory_core_paper")


def offdiagonal(matrix: np.ndarray) -> np.ndarray:
    return matrix - np.diag(np.diag(matrix))


def strong_core_original_points() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    data = load_finite_size(RAW_ROOT, "amp_residual_covariance", "amp_Omega", "se_K", "se_Omega")
    gamma_index = int(np.argmax(data["gammas"]))
    sizes = np.prod(data["dimension_sets"], axis=1) ** (1.0 / 3.0)
    means = np.empty((len(sizes), 4))
    errors = np.empty_like(means)
    for size_index in range(len(sizes)):
        block = (gamma_index, size_index)
        se_k = data["se_K"][block]
        se_omega = data["se_Omega"][block]
        residuals = data["amp_residual_covariance"][block]
        reactions = data["amp_Omega"][block]
        horizon = se_k.shape[1] - 1
        seed_count = len(residuals)
        seed_values = np.empty((seed_count, 4))
        for seed_index in range(seed_count):
            energies = np.zeros(8)
            for mode in range(3):
                for time in range(horizon + 1):
                    for lag in range(time + 1):
                        # Keep MATLAB's column-major summation order for Frobenius norms.
                        empirical = np.asfortranarray(residuals[seed_index, mode, time, lag])
                        target = np.asfortranarray(se_k[mode, time, lag])
                        difference = empirical - target
                        energies[0] += np.linalg.norm(difference, "fro") ** 2
                        energies[1] += np.linalg.norm(target, "fro") ** 2
                        energies[4] += np.linalg.norm(
                            offdiagonal(difference), "fro"
                        ) ** 2
                        energies[5] += np.linalg.norm(
                            offdiagonal(target), "fro"
                        ) ** 2
                    if time >= 1:
                        empirical = np.asfortranarray(reactions[seed_index, mode, time])
                        target = np.asfortranarray(se_omega[mode, time])
                        difference = empirical - target
                        energies[2] += np.linalg.norm(difference, "fro") ** 2
                        energies[3] += np.linalg.norm(target, "fro") ** 2
                        energies[6] += np.linalg.norm(
                            offdiagonal(difference), "fro"
                        ) ** 2
                        energies[7] += np.linalg.norm(
                            offdiagonal(target), "fro"
                        ) ** 2
            entry_counts = np.array([
                3 * (horizon + 1) * (horizon + 2) // 2 * 4,
                3 * horizon * 4,
            ] * 2)
            reference_energies = energies[1::2]
            if np.any(reference_energies <= 1e-12 * entry_counts):
                raise ValueError(
                    "Near-zero pooled reference: report absolute errors, not relative ones."
                )
            seed_values[seed_index] = np.sqrt(energies[::2] / reference_energies)
        means[size_index] = np.mean(seed_values, axis=0)
        errors[size_index] = np.std(seed_values, axis=0, ddof=1) / math.sqrt(
            seed_count
        )
    return sizes, means, errors


def plot_strong_core() -> None:
    sizes, means, errors = strong_core_original_points()
    extension = read_csv("large_strong_core_summary_paper.csv")
    extension_sizes = np.asarray([number(row, "geometric_size") for row in extension])
    mean_fields = [
        "k_history_pooled_relative_rms_mean",
        "omega_pooled_relative_rms_mean",
        "offdiagonal_k_history_pooled_relative_rms_mean",
        "offdiagonal_omega_pooled_relative_rms_mean",
    ]
    error_fields = [field.replace("_mean", "_standard_error") for field in mean_fields]
    extension_means = np.asarray(
        [[number(row, field) for field in mean_fields] for row in extension]
    )
    extension_errors = np.asarray(
        [[number(row, field) for field in error_fields] for row in extension]
    )
    sizes = np.concatenate([sizes, extension_sizes])
    means = np.vstack([means, extension_means])
    errors = np.vstack([errors, extension_errors])
    order = np.argsort(sizes)
    sizes, means, errors = sizes[order], means[order], errors[order]

    series = [
        (r"Residual covariance $\widehat K$", BLUE, "o", "-"),
        (r"Onsager reaction $\Omega$", TEAL, "s", "-"),
        ("Off-diagonal residual covariance", VIOLET, "D", "--"),
        (r"Off-diagonal $\Omega$", RED, "^", "--"),
    ]
    fig, ax = plt.subplots(figsize=(5.25, 2.8))
    for index, (label, color, marker, linestyle) in enumerate(series):
        errorbar(
            ax,
            sizes,
            means[:, index],
            errors[:, index],
            color=color,
            marker=marker,
            linestyle=linestyle,
            label=label,
            open_marker=index >= 2,
            linewidth=1.55,
        )
    ax.set_xlabel(r"Reference ambient size $I$")
    ax.set_ylabel("Pooled relative Frobenius error")
    ax.set_xlim(0.88 * np.min(sizes), 1.025 * np.max(sizes))
    ax.set_ylim(0, 1.14 * np.max(means + errors))
    ax.legend(loc="upper right", ncol=2, columnspacing=0.9, handlelength=2.1)
    style_axis(ax)
    fig.subplots_adjust(left=0.13, right=0.985, bottom=0.18, top=0.87)
    save_pair(fig, "strong_core_stress_paper")


def plot_representation() -> None:
    rows = [
        row
        for row in read_csv("representation_summary_representation.csv")
        if row["variant"] == "mixed"
    ]
    rows.sort(key=lambda row: number(row, "geometric_size"))
    x = np.asarray([number(row, "geometric_size") for row in rows])
    specs = [
        (
            "top_cca_absolute_error_mean",
            "top_cca_absolute_error_standard_error",
            "Absolute error",
        ),
        (
            "probe_risk_relative_error_mean",
            "probe_risk_relative_error_standard_error",
            "Relative error",
        ),
    ]
    fig, axes = plt.subplots(
        1,
        2,
        figsize=(6.45, 2.5),
        gridspec_kw={"wspace": 0.27},
    )
    for ax, (mean_field, error_field, ylabel) in zip(axes, specs):
        y = np.asarray([number(row, mean_field) for row in rows])
        yerr = np.asarray([number(row, error_field) for row in rows])
        errorbar(
            ax,
            x,
            y,
            yerr,
            color=BLUE,
            marker="o",
        )
        ax.set_xlabel(r"Reference ambient size $I$")
        ax.set_ylabel(ylabel)
        ax.set_ylim(0, 1.12 * np.max(y + yerr))
        style_axis(ax)
    fig.subplots_adjust(left=0.075, right=0.995, bottom=0.20, top=0.87)
    save_pair(fig, "representation_calibration_main_representation")


def plot_unequal_gaussian_mse() -> None:
    """Plot the existing fixed-T=3 coverage data, not a recovery-selected run."""
    rows=read_csv("unequal_gaussian_mmse_formal_recovery.csv")
    config=json.loads((EXPERIMENT_ROOT / "configs" / "unequal_gaussian_mmse.json").read_text())
    expected=sorted([r for r in rows if int(r["size_index"])==0],key=lambda r:int(r["time"]))
    times=np.asarray([int(r["time"]) for r in expected])
    assert np.array_equal(times,np.arange(config["horizon"]+2))
    fig,ax=plt.subplots(figsize=(5.5,2.85))
    ax.plot(times,[number(r,"mse") for r in expected],color=CHARCOAL,
            linewidth=1.8,label="Deterministic SE",zorder=2)
    for size_index,color,marker,dims in zip((1,2,3),(BLUE,TEAL,RED),("o","s","^"),config["dimension_sets"]):
        selected=[r for r in rows if int(r["size_index"])==size_index]
        for time in times:
            actual_seeds=[int(r["seed"]) for r in selected if int(r["time"])==time]
            assert sorted(actual_seeds)==sorted(config["finite_seeds"])
        x,y,yerr=grouped_mean_se(selected,"time","mse")
        label=r"$"+r"\times".join(str(n) for n in dims)+r"$"
        errorbar(ax,x,y,yerr,color=color,marker=marker,linestyle="none",
                 label=label,open_marker=True)
    ax.axhline(1-config["initial_signal_weight"],color=MID_GRAY,
               linestyle=":",linewidth=1.1,label="Retain initialization (population)")
    ax.set(xlabel=r"Factor-iterate index $t$",ylabel="Factor MSE per entry",ylim=(.33,.99))
    ax.set_xticks(times)
    ax.xaxis.label.set_size(9); ax.yaxis.label.set_size(9)
    ax.tick_params(labelsize=8.5)
    ax.legend(loc="lower right",fontsize=7.8,handlelength=2.0,
              frameon=True,facecolor="white",edgecolor="none",framealpha=1)
    style_axis(ax)
    fig.subplots_adjust(left=.11,right=.99,bottom=.2,top=.97)
    save_pair(fig,"unequal_gaussian_mse_trajectory")


def plot_local_stability() -> None:
    points = read_csv("local_stability_paper.csv")
    summary = read_csv("local_stability_summary_paper.csv")[0]
    epsilon_0 = np.asarray([number(row, "epsilon_0") for row in points])
    epsilon_1 = np.asarray([number(row, "epsilon_1") for row in points])
    ratio = np.asarray(
        [number(row, "epsilon_1_over_epsilon_0_squared") for row in points]
    )
    exponent = number(summary, "target_exponent")
    limit = number(summary, "population_ratio_limit")
    guide = limit * epsilon_0**exponent

    fig, axes = plt.subplots(
        1,
        2,
        figsize=(5.5, 2.95),
        gridspec_kw={"wspace": 0.43},
    )
    ax = axes[0]
    ax.loglog(
        epsilon_0,
        epsilon_1,
        color=BLUE,
        marker="o",
        label="One-step SE",
        zorder=3,
    )
    ax.loglog(
        epsilon_0,
        guide,
        color=CHARCOAL,
        linestyle="--",
        label=r"$C_0\epsilon_0^2$",
        zorder=3,
    )
    ax.set_xlabel(r"$\epsilon_0$")
    ax.set_ylabel(r"$\epsilon_1$")
    ax.legend(loc="upper left",fontsize=8)
    style_log_axis(ax,minor_grid=False)

    ax = axes[1]
    ax.semilogx(
        epsilon_0,
        ratio,
        color=BLUE,
        marker="o",
        label="Population ratio",
        zorder=3,
    )
    ax.axhline(
        limit,
        color=CHARCOAL,
        linestyle="--",
        linewidth=1.4,
        label="Zero-overlap limit",
    )
    for value in (
        number(summary, "fit_min_epsilon"),
        number(summary, "fit_max_epsilon"),
    ):
        ax.axvline(value, color=MID_GRAY, linestyle=":", linewidth=0.9)
    ax.set_xlabel(r"$\epsilon_0$")
    ax.set_ylabel(r"$\epsilon_1/\epsilon_0^2$")
    fit_handle = Line2D([], [], color=MID_GRAY, linestyle=":", label="Fit window")
    handles, labels = ax.get_legend_handles_labels()
    ax.legend(handles + [fit_handle], labels + ["Fit window"], loc="lower left",fontsize=8,
              frameon=True,facecolor="white",edgecolor="none",framealpha=1)
    style_log_axis(ax,minor_grid=False)
    for axis in axes:
        axis.xaxis.label.set_size(9); axis.yaxis.label.set_size(9)
        axis.tick_params(labelsize=8.5)

    fig.subplots_adjust(left=0.10, right=0.99, bottom=0.20, top=0.88)
    save_pair(fig, "local_stability_paper")


def aggregate_rows(
    rows: Iterable[dict[str, str]],
    x_field: str,
    y_field: str,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    return grouped_mean_se(rows, x_field, y_field)


def plot_order_four() -> None:
    trajectory = read_csv("order_four_trajectory_paper.csv")
    summary_rows = read_csv("order_four_summary_paper.csv")
    local = read_csv("order_four_local_stability_paper.csv")
    local_summary = read_csv("order_four_local_stability_summary_paper.csv")[0]
    maximum_size = max(int(number(row, "size_index")) for row in trajectory)
    largest = [
        row for row in trajectory if int(number(row, "size_index")) == maximum_size
    ]

    fig, axes = plt.subplots(
        2,
        2,
        figsize=(5.5, 5.25),
        gridspec_kw={"hspace": 0.49, "wspace": 0.43},
    )
    ax = axes[0, 0]
    x, y, yerr = aggregate_rows(largest, "time", "empirical_k12")
    se_by_time = {
        number(row, "time"): number(row, "se_k12") for row in largest
    }
    se = np.asarray([se_by_time[value] for value in x])
    errorbar(
        ax,
        x,
        y,
        yerr,
        color=BLUE,
        marker="o",
        label="Empirical",
        linestyle="none",
    )
    ax.plot(
        x,
        se,
        color=BLUE,
        linestyle="-",
        label="SE",
    )
    ax.set_xlabel(r"Iteration $t$")
    ax.set_ylabel(r"$\widehat K_1^{t,t}(1,2)$")
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.legend(loc="upper right",fontsize=8)
    style_axis(ax)

    ax = axes[0, 1]
    omega_rows = [row for row in largest if number(row, "time") > 0]
    x, y, yerr = aggregate_rows(omega_rows, "time", "empirical_omega12")
    se_by_time = {
        number(row, "time"): number(row, "se_omega12") for row in omega_rows
    }
    se = np.asarray([se_by_time[value] for value in x])
    errorbar(
        ax,
        x,
        y,
        yerr,
        color=TEAL,
        marker="s",
        label="Empirical",
        linestyle="none",
    )
    ax.plot(
        x,
        se,
        color=TEAL,
        linestyle="-",
        label="SE",
    )
    ax.set_xlabel(r"Iteration $t$")
    ax.set_ylabel(r"$\Omega_1^t(1,2)$")
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.legend(loc="upper right",fontsize=8)
    style_axis(ax)

    ax = axes[1, 0]
    for field, label, color, marker in (
        ("k_history_pooled_relative_error", r"$\widehat K$ vs SE", BLUE, "o"),
        ("omega_history_pooled_relative_error", r"$\Omega$ history", TEAL, "s"),
    ):
        x, y, yerr = aggregate_rows(summary_rows, "geometric_size", field)
        errorbar(
            ax,
            x,
            y,
            yerr,
            color=color,
            marker=marker,
            label=label,
        )
    ax.set_xlabel(r"Reference ambient size $I$")
    ax.set_ylabel("Pooled relative error")
    ax.set_ylim(0, None)
    ax.legend(loc="upper right",fontsize=8)
    style_axis(ax)

    ax = axes[1, 1]
    epsilon_0 = np.asarray([number(row, "epsilon_0") for row in local])
    epsilon_1 = np.asarray([number(row, "epsilon_1") for row in local])
    exponent = number(local_summary, "target_exponent")
    limit = number(local_summary, "population_ratio_limit")
    ax.loglog(
        epsilon_0,
        epsilon_1,
        color=BLUE,
        marker="o",
        label="One-step SE",
        zorder=3,
    )
    ax.loglog(
        epsilon_0,
        limit * epsilon_0**exponent,
        color=CHARCOAL,
        linestyle="--",
        label=r"$C_0\epsilon_0^3$",
        zorder=3,
    )
    ax.set_xlabel(r"$\epsilon_0$")
    ax.set_ylabel(r"$\epsilon_1$")
    ax.legend(loc="upper left",fontsize=8)
    style_log_axis(ax,minor_grid=False)
    for axis in axes.flat:
        axis.xaxis.label.set_size(9); axis.yaxis.label.set_size(9)
        axis.tick_params(labelsize=8.5)

    fig.subplots_adjust(left=0.10, right=0.99, bottom=0.10, top=0.94)
    save_pair(fig, "order_four_paper")


FIGURE_BUILDERS = {
    "equal-energy": plot_equal_energy,
    "unequal-gaussian-mse": plot_unequal_gaussian_mse,
    "surrogate-selection-main": plot_surrogate_ranking_selection_main,
    "reaction-factorization": plot_reaction_factorization,
    "core-validation-main": plot_core_validation_main,
    "reaction-substitutes-appendix": plot_reaction_substitutes_appendix,
    "theory-core-appendix": plot_theory_core_appendix,
    "strong-core": plot_strong_core,
    "representation": plot_representation,
    "local-stability": plot_local_stability,
    "order-four": plot_order_four,
}


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Redraw ICLR paper figures from frozen result artifacts."
    )
    parser.add_argument(
        "--only",
        nargs="+",
        choices=sorted(FIGURE_BUILDERS),
        help="Redraw only the named figure groups (default: all).",
    )
    return parser.parse_args()


def main() -> None:
    configure_matplotlib()
    args = parse_args()
    selected = args.only or list(FIGURE_BUILDERS)
    for name in selected:
        FIGURE_BUILDERS[name]()
        print(f"redrew {name}")
    print(f"wrote figures to {FIGURE_ROOT}")


if __name__ == "__main__":
    main()
