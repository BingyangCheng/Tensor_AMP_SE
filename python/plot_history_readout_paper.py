#!/usr/bin/env python3
"""Plot the frozen history-readout noise sweep, without rerunning experiments."""
from pathlib import Path
import json

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.font_manager import fontManager
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FixedFormatter, NullLocator
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "results" / "low_nu_history_readout"
OUT = ROOT / "results" / "figures"
NOISES = [0.05, 0.1, 0.2, 0.5]
BLUE, TEAL, RED = "#0F4D92", "#42949E", "#B64342"
GRAY, BLACK = "#929292", "#424242"


def load(noise, size):
    path = DATA / f"noise_{round(100 * noise):03d}" / "finite" / f"size_{size}_summary.json"
    row = json.loads(path.read_text())
    assert row["completed_seeds"] == row["required_seeds"] == 30
    assert row["nu"] == noise
    return row


def setup():
    # Make standalone and combined reference redraws use the same style.
    mpl.rcdefaults()
    mpl.rcParams.update({
        "font.family": "Arial", "font.sans-serif": ["Arial"],
        "mathtext.fontset": "custom",
        "mathtext.rm": "Arial", "mathtext.it": "Arial:italic",
        "mathtext.bf": "Arial:bold", "mathtext.bfit": "Arial:bold:italic",
        "mathtext.sf": "Arial", "mathtext.tt": "Arial", "mathtext.cal": "Arial",
        "mathtext.fallback": "stix", "font.size": 12,
        "axes.labelsize": 12, "axes.linewidth": 0.9,
        "xtick.labelsize": 11.5, "ytick.labelsize": 11.5,
        "axes.spines.top": False, "axes.spines.right": False,
        "legend.frameon": False, "legend.fontsize": 11.5,
        "pdf.fonttype": 42, "ps.fonttype": 42, "svg.fonttype": "none",
        "savefig.facecolor": "white", "figure.facecolor": "white",
    })
    if not any(font.name == "Arial" for font in fontManager.ttflist):
        mpl.rcParams.update({"font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans"})


def main():
    setup()
    OUT.mkdir(parents=True, exist_ok=True)
    largest = [load(nu, 3) for nu in NOISES]
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.1, 3.1))
    fig.subplots_adjust(left=0.09, right=0.985, bottom=0.19, top=0.80, wspace=0.40)
    styles = [
        ("raw", r"Raw $X^4$", 2, GRAY, "x", ":"),
        ("initial", r"Retain $X^0$", 0, "#777777", "^", ":"),
        ("calibrated", r"Calibrated $X^0$", 1, BLACK, "D", "-."),
        ("first", r"$[X^0,B^0]$", None, TEAL, "o", "-"),
        ("full", r"$[X^0,B^{0:3}]$", None, BLUE, "s", "-"),
    ]
    handles = []
    for key, label, fixed, color, marker, line in styles:
        indices = [fixed if fixed is not None else row[
            "first_field_index" if key == "first" else "full_history_index"] - 1 for row in largest]
        y = np.array([row["mean_mse"][k] for row, k in zip(largest, indices)])
        error = np.array([row["mse_standard_error"][k] for row, k in zip(largest, indices)])
        left.errorbar(NOISES, y, yerr=error, color=color, marker=marker,
                      linestyle=line, linewidth=1.35, markersize=4, capsize=2, elinewidth=0.8)
        handles.append(Line2D([], [], color=color, marker=marker, linestyle=line,
                              linewidth=1.35, markersize=4, label=label))
        if key in {"first", "full"}:
            target = [row["se_prediction"][k] for row, k in zip(largest, indices)]
            left.plot(NOISES, target, color=color, linestyle="--", linewidth=1.15)
    handles.append(Line2D([], [], color=BLACK, linestyle="--", label="SE prediction"))
    fig.legend(handles=handles, ncol=3, loc="upper center", bbox_to_anchor=(0.5, 1.025),
               columnspacing=1.4, handlelength=1.9, handletextpad=0.5)
    left.set_xscale("log")
    left.xaxis.set_major_locator(FixedLocator(NOISES))
    left.xaxis.set_major_formatter(FixedFormatter(["0.05", "0.1", "0.2", "0.5"]))
    left.xaxis.set_minor_locator(NullLocator())
    left.set_xlim(0.043, 0.58)
    left.set_ylim(0, 1.02)
    left.set_xlabel(r"Noise coefficient $\nu$")
    left.set_ylabel("Factor MSE per entry")
    left.grid(axis="y", color="#e1e1e1", linewidth=0.5)
    for size, color, marker in [(1, RED, "^"), (2, TEAL, "D"), (3, BLUE, "o")]:
        rows = [load(nu, size) for nu in NOISES]
        indices = [row["full_history_index"] - 1 for row in rows]
        x = [row["se_prediction"][k] for row, k in zip(rows, indices)]
        y = [row["mean_mse"][k] for row, k in zip(rows, indices)]
        error = [row["mse_standard_error"][k] for row, k in zip(rows, indices)]
        label = r"$" + r"\times".join(map(str, rows[0]["dimensions"])) + r"$"
        right.errorbar(x, y, yerr=error, color=color, marker=marker, linestyle="none",
                       markersize=4.3, capsize=2, elinewidth=0.8, label=label)
    right.plot([0, 0.65], [0, 0.65], color=GRAY, linestyle=":", linewidth=1, zorder=0)
    right.set_xlim(0.045, 0.335)
    right.set_ylim(0.03, 0.64)
    right.set_xlabel("SE-predicted full-history MSE")
    right.set_ylabel("Mean finite-system MSE")
    right.legend(loc="upper left", fontsize=11.5, handletextpad=0.3, labelspacing=0.4)
    right.grid(axis="y", color="#e1e1e1", linewidth=0.5)
    for extension in ("pdf", "png"):
        fig.savefig(OUT / f"history_readout_main.{extension}", dpi=300,
                    bbox_inches="tight", pad_inches=0.035)
    plt.close(fig)


if __name__ == "__main__":
    main()
