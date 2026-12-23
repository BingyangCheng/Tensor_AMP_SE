#!/usr/bin/env python3
"""Freeze the paper's random map panel and evaluate its independent SE loss."""

from __future__ import annotations

import argparse
import copy
import csv
import json
import math
import platform
import random
import time
from pathlib import Path
from typing import Any

import torch

from differentiable_se import deployed_map, evaluate_map_se, load_se_specs


ROOT = Path(__file__).resolve().parent
ALLOWED_MODEL_OVERRIDES = frozenset({"gamma", "nu"})


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--config",
        type=Path,
        default=ROOT / "configs" / "surrogate_ranking.json",
    )
    parser.add_argument("--output", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--table", type=Path)
    return parser.parse_args()


def resolve_relative(path: str | Path, parent: Path) -> Path:
    candidate = Path(path)
    return candidate if candidate.is_absolute() else parent / candidate


def resolve_model(config: dict[str, Any], base: dict[str, Any]) -> dict[str, Any]:
    """Apply the narrow, auditable model override used by replications."""

    overrides = config.get("model_overrides", {})
    if not isinstance(overrides, dict):
        raise ValueError("model_overrides must be a JSON object.")
    unknown = set(overrides) - ALLOWED_MODEL_OVERRIDES
    if unknown:
        raise ValueError(
            "Unsupported model_overrides fields: " + ", ".join(sorted(unknown))
        )
    model = copy.deepcopy(base["model"])
    for name, raw_value in overrides.items():
        if isinstance(raw_value, bool):
            raise ValueError(f"model_overrides.{name} must be numeric.")
        value = float(raw_value)
        if not math.isfinite(value):
            raise ValueError(f"model_overrides.{name} must be finite.")
        if name == "nu" and value <= 0:
            raise ValueError("model_overrides.nu must be positive.")
        model[name] = value
    return model


def validate_config(config: dict[str, Any], base: dict[str, Any]) -> None:
    if int(config.get("schema_version", -1)) != 1:
        raise ValueError("Surrogate-validation schema_version must equal 1.")
    resolved_model = resolve_model(config, base)
    family = config["candidate_family"]
    count = int(family["count"])
    if count < 3:
        raise ValueError("At least three frozen candidates are required.")
    weight = family["weight_distribution"]
    amplitude = family["amplitude_distribution"]
    if weight["kind"] != "iid_uniform" or amplitude["kind"] != "uniform":
        raise ValueError("Only the frozen uniform candidate family is supported.")
    weight_low, weight_high = float(weight["low"]), float(weight["high"])
    amp_low, amp_high = float(amplitude["low"]), float(amplitude["high"])
    if not (-3 < weight_low < weight_high < 3):
        raise ValueError("Candidate weights must stay strictly inside (-3,3).")
    if not (0.05 < amp_low < amp_high < 3):
        raise ValueError("Candidate amplitudes must stay inside (0.05,3).")

    validation = config["surrogate_validation"]
    if int(validation["sample_count_per_mode"]) < 1:
        raise ValueError("SE validation sample count must be positive.")
    if not validation["seeds"]:
        raise ValueError("At least one independent SE validation seed is required.")
    deployment = config["deployment"]
    analysis = config["analysis"]
    if int(analysis["top_k"]) >= count:
        raise ValueError("top_k must be smaller than the candidate count.")

    seed_groups = {
        "candidate_generation": [int(family["generation_seed"])],
        "surrogate_validation": [int(v) for v in validation["seeds"]],
        "deployment_test": [int(v) for v in deployment["test_seeds"]],
        "deployment_se_reference": [
            int(v) for v in deployment["se_reference_seeds"]
        ],
        "bootstrap": [int(analysis["bootstrap_seed"])],
    }
    flattened = [seed for values in seed_groups.values() for seed in values]
    if len(flattened) != len(set(flattened)):
        raise ValueError(f"Surrogate-validation seed groups overlap: {seed_groups}")

    formal = bool(config.get("frozen_before_formal_run", False))
    if not formal:
        return
    if str(base.get("name")) != "surrogate_model" or not bool(
        base.get("frozen_before_formal_run", False)
    ):
        raise ValueError("Formal surrogate validation must use the reported base model.")
    overrides = config.get("model_overrides", {})
    if not overrides:
        formal_variant = "base"
    elif overrides == {"nu": 0.6}:
        formal_variant = "nu06"
    else:
        raise ValueError(
            "Formal surrogate validation recognizes only the base model or the "
            "frozen nu=0.6 replication."
        )
    if formal_variant == "base" and resolved_model != base["model"]:
        raise ValueError("Base formal surrogate unexpectedly changes the model.")
    if formal_variant == "nu06":
        expected_model = copy.deepcopy(base["model"])
        expected_model["nu"] = 0.6
        if resolved_model != expected_model:
            raise ValueError("The nu=0.6 replication changes another model field.")
    if count != 64 or int(analysis["top_k"]) != 8:
        raise ValueError("Formal surrogate validation fixes 64 candidates and top_k=8.")
    if int(family["generation_seed"]) != 11001:
        raise ValueError("Formal candidate-generation seed must equal 11001.")
    if not (
        weight_low == -1.0
        and weight_high == 1.0
        and amp_low == 0.55
        and amp_high == 1.75
    ):
        raise ValueError("Formal candidate-family bounds differ from the protocol.")
    if int(validation["sample_count_per_mode"]) != 65536:
        raise ValueError("Formal SE validation fixes 65,536 rows per mode.")
    expected_validation_seeds = (
        [11101, 11102, 11103]
        if formal_variant == "base"
        else [12101, 12102, 12103]
    )
    if validation["seeds"] != expected_validation_seeds:
        raise ValueError("Formal SE-validation seeds differ from the protocol.")
    required_sizes = [[48, 60, 72], [72, 90, 108], [120, 150, 180]]
    if deployment["test_mode_sizes"] != required_sizes:
        raise ValueError("Formal deployment sizes differ from the frozen protocol.")
    expected_test_seeds = (
        list(range(11201, 11209))
        if formal_variant == "base"
        else list(range(12201, 12209))
    )
    if deployment["test_seeds"] != expected_test_seeds:
        raise ValueError("Formal finite-test seeds differ from the protocol.")
    expected_reference_seeds = (
        [11151, 11152, 11153]
        if formal_variant == "base"
        else [12151, 12152, 12153]
    )
    if deployment["se_reference_seeds"] != expected_reference_seeds:
        raise ValueError("Formal MATLAB SE-reference seeds differ from the protocol.")
    if int(deployment["se_reference_samples_per_mode"]) != 120000:
        raise ValueError("Formal MATLAB SE audit fixes 120,000 rows per mode.")
    expected_analysis = {
        "top_k": 8,
        "bootstrap_repetitions": 5000,
        "bootstrap_seed": 11301 if formal_variant == "base" else 12301,
    }
    if analysis != expected_analysis:
        raise ValueError("Formal analysis settings differ from the reported configuration.")


def generate_candidates(config: dict[str, Any]) -> list[dict[str, Any]]:
    family = config["candidate_family"]
    weight_spec = family["weight_distribution"]
    amplitude_spec = family["amplitude_distribution"]
    rng = random.Random(int(family["generation_seed"]))
    candidates: list[dict[str, Any]] = []
    for index in range(1, int(family["count"]) + 1):
        weight = [
            [
                rng.uniform(float(weight_spec["low"]), float(weight_spec["high"]))
                for _ in range(2)
            ]
            for _ in range(2)
        ]
        amplitude = rng.uniform(
            float(amplitude_spec["low"]), float(amplitude_spec["high"])
        )
        candidates.append(
            {
                "map_index": index,
                "name": f"surrogate_{index:03d}",
                "source": "fixed_baseline",
                "candidate_family": "iid_uniform_panel",
                "denoiser": {
                    "type": "tanh",
                    "weight": weight,
                    "amplitude": amplitude,
                },
            }
        )
    return candidates


def seed_partition(config: dict[str, Any]) -> dict[str, list[int]]:
    return {
        "candidate_generation": [int(config["candidate_family"]["generation_seed"])],
        "validation": [int(v) for v in config["surrogate_validation"]["seeds"]],
        "deployment_test": [int(v) for v in config["deployment"]["test_seeds"]],
        "deployment_se_reference": [
            int(v) for v in config["deployment"]["se_reference_seeds"]
        ],
        "bootstrap": [int(config["analysis"]["bootstrap_seed"])],
    }


def write_candidate_table(path: Path, candidates: list[dict[str, Any]]) -> None:
    fields = [
        "map_index",
        "map_name",
        "se_validation_loss_mean",
        "se_validation_loss_standard_deviation",
        "weight_11",
        "weight_12",
        "weight_21",
        "weight_22",
        "amplitude",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        for candidate in candidates:
            denoiser = candidate["denoiser"]
            validation = candidate["surrogate_validation"]
            weight = denoiser["weight"]
            writer.writerow(
                {
                    "map_index": candidate["map_index"],
                    "map_name": candidate["name"],
                    "se_validation_loss_mean": validation["loss_mean"],
                    "se_validation_loss_standard_deviation": validation[
                        "loss_standard_deviation"
                    ],
                    "weight_11": weight[0][0],
                    "weight_12": weight[0][1],
                    "weight_21": weight[1][0],
                    "weight_22": weight[1][1],
                    "amplitude": denoiser["amplitude"],
                }
            )


def main() -> None:
    args = parse_args()
    config_path = args.config.resolve()
    config = json.loads(config_path.read_text(encoding="utf-8"))
    base_path = resolve_relative(config["base_model_config"], config_path.parent)
    base = json.loads(base_path.read_text(encoding="utf-8"))
    validate_config(config, base)
    effective_base = copy.deepcopy(base)
    effective_base["model"] = resolve_model(config, base)
    validation_spec = config["surrogate_validation"]
    model, evaluation = load_se_specs(
        effective_base, int(validation_spec["sample_count_per_mode"])
    )
    candidates = generate_candidates(config)
    started = time.perf_counter()
    for candidate in candidates:
        row_map = deployed_map(
            candidate["denoiser"], dtype=torch.float64, device=torch.device("cpu")
        )
        candidate["surrogate_validation"] = evaluate_map_se(
            model,
            evaluation,
            row_map,
            [int(seed) for seed in validation_spec["seeds"]],
            sample_count=int(validation_spec["sample_count_per_mode"]),
        )
        print(
            f"  candidate {candidate['map_index']}/{len(candidates)} "
            f"SE loss={candidate['surrogate_validation']['loss_mean']:.6f}"
        )
    validation_wall_seconds = time.perf_counter() - started

    tag = str(config["name"])
    output_path = args.output or ROOT / "results" / f"{tag}_validation.json"
    export_path = (
        args.export or ROOT / "exports" / f"frozen_map_deployment_{tag}.json"
    )
    table_path = args.table or ROOT / "results" / f"{tag}_candidates.csv"
    partition = seed_partition(config)
    common = {
        "schema_version": 1,
        "purpose": "Frozen-map SE surrogate validation",
        "source_config_path": str(Path("python") / "configs" / config_path.name),
        "base_model_config": str(Path("python") / "configs" / base_path.name),
        "base_model": base["model"],
        "model_overrides": config.get("model_overrides", {}),
        "model": effective_base["model"],
        "deployment": config["deployment"],
        "maps": candidates,
        "same_weights_across_all_test_sizes": True,
        "seed_partition": partition,
        "candidate_generation_seed": int(
            config["candidate_family"]["generation_seed"]
        ),
        "candidate_family": config["candidate_family"],
        "surrogate_validation": validation_spec,
    }
    result = {
        **common,
        "runtime": {
            "python": platform.python_version(),
            "torch": torch.__version__,
            "validation_wall_seconds": validation_wall_seconds,
        },
        "frozen_before_formal_run": bool(config["frozen_before_formal_run"]),
        "analysis": config["analysis"],
    }
    output_path.parent.mkdir(parents=True, exist_ok=True)
    export_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    export_path.write_text(json.dumps(common, indent=2) + "\n", encoding="utf-8")
    write_candidate_table(table_path, candidates)
    print(f"Wrote validation record: {output_path}")
    print(f"Wrote MATLAB export: {export_path}")
    print(f"Wrote candidate table: {table_path}")


if __name__ == "__main__":
    main()
