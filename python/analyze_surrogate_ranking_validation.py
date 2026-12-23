#!/usr/bin/env python3
"""Analyze SE-loss versus finite-deployment loss for a frozen map panel."""

from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.stats import hypergeom, pearsonr, rankdata, spearmanr


ROOT = Path(__file__).resolve().parent
EXPERIMENT_ROOT = ROOT.parent


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--config",
        type=Path,
        default=ROOT / "configs" / "surrogate_ranking.json",
    )
    parser.add_argument("--export", type=Path)
    parser.add_argument("--summary", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--table", type=Path)
    return parser.parse_args()


def correlation_pair(x: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    return float(pearsonr(x, y).statistic), float(spearmanr(x, y).statistic)


def bootstrap_intervals(
    x: np.ndarray,
    y: np.ndarray,
    repetitions: int,
    seed: int,
) -> dict[str, list[float]]:
    rng = np.random.default_rng(seed)
    pearson_values: list[float] = []
    spearman_values: list[float] = []
    count = x.size
    for _ in range(repetitions):
        indices = rng.integers(0, count, count)
        x_sample, y_sample = x[indices], y[indices]
        if np.ptp(x_sample) == 0 or np.ptp(y_sample) == 0:
            continue
        pearson, spearman = correlation_pair(x_sample, y_sample)
        if math.isfinite(pearson) and math.isfinite(spearman):
            pearson_values.append(pearson)
            spearman_values.append(spearman)
    if not pearson_values:
        raise RuntimeError("No nondegenerate bootstrap samples were available.")
    return {
        "pearson_95_interval": np.quantile(
            pearson_values, [0.025, 0.975]
        ).tolist(),
        "spearman_95_interval": np.quantile(
            spearman_values, [0.025, 0.975]
        ).tolist(),
        "valid_bootstrap_repetitions": len(pearson_values),
    }


def summarize_pair(
    label: str,
    x: np.ndarray,
    y: np.ndarray,
    top_k: int,
    bootstrap_repetitions: int,
    bootstrap_seed: int,
) -> dict[str, Any]:
    pearson, spearman = correlation_pair(x, y)
    se_order = np.argsort(x, kind="stable")
    finite_order = np.argsort(y, kind="stable")
    overlap = len(set(se_order[:top_k]) & set(finite_order[:top_k]))
    se_best = int(se_order[0])
    finite_ranks = rankdata(y, method="min").astype(int)
    finite_minimum = float(np.min(y))
    result: dict[str, Any] = {
        "label": label,
        "candidate_count": int(x.size),
        "pearson": pearson,
        "spearman": spearman,
        "top_k": top_k,
        "top_k_overlap": overlap,
        "top_k_overlap_hypergeometric_p_value": float(
            hypergeom.sf(overlap - 1, x.size, top_k, top_k)
        ),
        "se_best_map_zero_based_index": se_best,
        "se_best_finite_rank": int(finite_ranks[se_best]),
        "se_best_finite_relative_regret": (
            float(y[se_best] - finite_minimum) / max(abs(finite_minimum), np.finfo(float).eps)
        ),
    }
    result.update(
        bootstrap_intervals(
            x,
            y,
            bootstrap_repetitions,
            bootstrap_seed,
        )
    )
    return result


def read_summary(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as handle:
        return list(csv.DictReader(handle))


def write_metrics_table(path: Path, rows: list[dict[str, Any]]) -> None:
    fields = [
        "label",
        "candidate_count",
        "pearson",
        "pearson_95_low",
        "pearson_95_high",
        "spearman",
        "spearman_95_low",
        "spearman_95_high",
        "top_k",
        "top_k_overlap",
        "top_k_overlap_hypergeometric_p_value",
        "se_best_map_name",
        "se_best_finite_rank",
        "se_best_finite_relative_regret",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        for row in rows:
            writer.writerow(
                {
                    **{field: row.get(field) for field in fields},
                    "pearson_95_low": row["pearson_95_interval"][0],
                    "pearson_95_high": row["pearson_95_interval"][1],
                    "spearman_95_low": row["spearman_95_interval"][0],
                    "spearman_95_high": row["spearman_95_interval"][1],
                }
            )


def main() -> None:
    args = parse_args()
    config_path = args.config.resolve()
    config = json.loads(config_path.read_text(encoding="utf-8"))
    tag = str(config["name"])
    export_path = args.export or ROOT / "exports" / f"frozen_map_deployment_{tag}.json"
    summary_path = (
        args.summary
        or EXPERIMENT_ROOT / "results" / "tables" / f"frozen_map_summary_{tag}.csv"
    )
    output_path = args.output or ROOT / "results" / f"{tag}_analysis.json"
    table_path = (
        args.table
        or EXPERIMENT_ROOT / "results" / "tables" / f"{tag}_correlations.csv"
    )
    export = json.loads(export_path.read_text(encoding="utf-8"))
    summary = read_summary(summary_path)
    maps = export["maps"]
    map_names = [str(entry["name"]) for entry in maps]
    x = np.asarray(
        [float(entry["surrogate_validation"]["loss_mean"]) for entry in maps]
    )
    grouped: dict[int, dict[str, float]] = {}
    matlab_se: dict[str, list[float]] = {name: [] for name in map_names}
    for row in summary:
        size_index = int(row["size_index"])
        grouped.setdefault(size_index, {})[row["map_name"]] = float(
            row["final_normalized_latent_mse_mean"]
        )
        matlab_se[row["map_name"]].append(
            float(row["se_final_normalized_latent_mse"])
        )
    if any(set(values) != set(map_names) for values in grouped.values()):
        raise ValueError("MATLAB summary does not contain every frozen candidate.")
    finite_by_size = [
        np.asarray([grouped[index][name] for name in map_names])
        for index in sorted(grouped)
    ]
    analysis = config["analysis"]
    top_k = int(analysis["top_k"])
    repetitions = int(analysis["bootstrap_repetitions"])
    bootstrap_seed = int(analysis["bootstrap_seed"])
    metric_rows = [
        summarize_pair(
            f"size_{index}",
            x,
            finite,
            top_k,
            repetitions,
            bootstrap_seed + index,
        )
        for index, finite in enumerate(finite_by_size, start=1)
    ]
    size_average = np.mean(np.stack(finite_by_size), axis=0)
    metric_rows.append(
        summarize_pair(
            "size_average",
            x,
            size_average,
            top_k,
            repetitions,
            bootstrap_seed + 100,
        )
    )
    for row in metric_rows:
        row["se_best_map_name"] = map_names[row["se_best_map_zero_based_index"]]

    matlab_se_mean = np.asarray(
        [float(np.mean(matlab_se[name])) for name in map_names]
    )
    cross_language_pearson, cross_language_spearman = correlation_pair(
        x, matlab_se_mean
    )
    cross_language_maximum_absolute_difference = float(
        np.max(np.abs(x - matlab_se_mean))
    )
    result = {
        "schema_version": 1,
        "purpose": "SE surrogate versus finite deployment analysis",
        "config": str(Path("python") / "configs" / config_path.name),
        "candidate_count": len(map_names),
        "metrics": metric_rows,
        "cross_language_se_audit": {
            "pearson": cross_language_pearson,
            "spearman": cross_language_spearman,
            "maximum_absolute_loss_difference": (
                cross_language_maximum_absolute_difference
            ),
        },
    }
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    write_metrics_table(table_path, metric_rows)

    for row in metric_rows:
        print(
            f"{row['label']}: Pearson={row['pearson']:.4f}, "
            f"Spearman={row['spearman']:.4f}, top-{top_k} "
            f"overlap={row['top_k_overlap']}, SE-best finite "
            f"rank={row['se_best_finite_rank']}"
        )
    print(f"Wrote analysis: {output_path}")
    print(f"Wrote metrics table: {table_path}")


if __name__ == "__main__":
    main()
