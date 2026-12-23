"""Figure 6, Table 3 and the unequal-channel covariance decomposition."""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

import h5py
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def read_rows(folder, name):
    return np.genfromtxt(folder / name, delimiter=",", names=True, ndmin=1)


def select(data, mask, key, expected):
    group = np.sort(data[mask], order=key)
    if not np.array_equal(group[key], expected):
        raise ValueError(f"Missing or duplicated {key} in {group.dtype.names}")
    return group


def equal_energy(tables):
    """Pool within each run, then average over the 30 shared seeds."""
    c = json.loads((ROOT / "configs/paper.json").read_text())["finite_size"]
    original = read_rows(tables, "finite_size_pooled_paper.csv")
    matched = read_rows(tables, "equal_energy_seeds.csv")
    by_time = read_rows(tables, "equal_energy_time.csv")
    rows = []
    n = len(c["seeds"])
    for gamma in c["gammas"]:
        for k, dims in enumerate(c["dimension_sets"], 1):
            def cell(data, key, expected):
                mask = (data["gamma"] == gamma) & (data["size_index"] == k)
                return select(data, mask, key, expected)

            baseline = cell(original, "seed_index", np.arange(1, n + 1))
            control = cell(matched, "seed", c["seeds"])
            parts = cell(by_time, "time", np.arange(c["horizon"] + 1))
            size = np.prod(dims) ** (1 / 3)
            if not (np.allclose(baseline["geometric_size"], size)
                    and np.allclose(control["I"], size)):
                raise ValueError("The paired tensor sizes differ.")
            a, b = baseline["pooled_overlap_error"], control["error"]
            if not np.isfinite([a, b, control["error_mc2"]]).all():
                raise ValueError("Non-finite trajectory error.")
            rows.append(dict(gamma=gamma, size_index=k, I=control["I"][0],
                             original_mean=a.mean(), original_se=a.std(ddof=1) / np.sqrt(n),
                             equal_mean=b.mean(), equal_se=b.std(ddof=1) / np.sqrt(n),
                             second_mc_mean=control["error_mc2"].mean(),
                             scatter_fraction=parts["scatter_squared"].sum() / parts["mse"].sum()))
    return rows


def energy_trends(rows):
    for gamma in sorted({r["gamma"] for r in rows}):
        group = [r for r in rows if r["gamma"] == gamma]
        x = np.log([r["I"] for r in group])
        y = np.log([r["equal_mean"] for r in group])
        slope = np.polyfit(x, y, 1)[0]
        print(f"gamma={gamma:g}  mean={group[-1]['equal_mean']:.3f}  "
              f"slope={slope:.2f}  scatter={group[-1]['scatter_fraction']:.1%}")
    last = [r for r in rows if r["size_index"] == rows[-1]["size_index"]]
    print(f"Endpoint gap: {last[-1]['original_mean'] - last[0]['original_mean']:.3f}"
          f" -> {last[-1]['equal_mean'] - last[0]['equal_mean']:.3f}")
    print("Largest mean shift with independent MC-SE:",
          f"{max(abs(r['equal_mean'] - r['second_mc_mean']) for r in rows):.4f}")


def hooi(tables):
    data = read_rows(tables, "hooi_seeds.csv")
    methods = ("calibrated_init", "full_history", "hooi_spectral", "hooi_warm")
    rows = []
    for nu in (0.5, 0.2, 0.1, 0.05):
        group = select(data, data["nu"] == nu, "seed", np.arange(62301, 62331))
        if not all(np.isfinite(group[m]).all() for m in methods):
            raise ValueError("Non-finite reconstruction loss.")
        rows.append(dict(nu=nu, **{m: group[m].mean() for m in methods}))
    print("Table 3 (nu, calibrated X0, history, spectral HOOI, warm HOOI)")
    for row in rows:
        print("  ".join(f"{v:.3f}" for v in row.values()))
    print("Maximum HOOI sweeps:", int(max(data["spec_sweeps"].max(), data["warm_sweeps"].max())))
    return rows


def load_k(path, variable, horizon, seed=None):
    """Read MATLAB v7.3 K(n,s,t), stored in reversed dimension order."""
    with h5py.File(path, "r") as f:
        record = f[variable]
        if seed is not None and record["seed"][()].item() != seed:
            raise ValueError(f"Seed mismatch in {path.name}")
        blocks = record["K"][...]
        return np.concatenate([
            f[blocks[t, s, mode]][...].ravel()
            for t in range(horizon + 1) for s in range(t + 1)
            for mode in range(blocks.shape[2])
        ])


def covariance_inputs(raw, config):
    """Stack the largest-size K histories with one row per realization."""
    seeds = config["finite_seeds"]
    size = len(config["dimension_sets"])
    horizon = config["horizon"]
    target = load_k(raw / "exact_se.mat", "exact", horizon)
    runs = np.stack([load_k(raw / f"size_{size}_seed_{s}.mat", "history", horizon, s)
                     for s in seeds])
    return dict(target=target, runs=runs, seeds=np.array(seeds))


def covariance(source):
    c = json.loads((ROOT / "configs/unequal_gaussian_mmse.json").read_text())
    if source == ROOT / "reference_results":
        with np.load(source / "raw/unequal_covariance.npz", allow_pickle=False) as archive:
            data = dict(archive)
    else:
        data = covariance_inputs(source / "raw" / (c["name"] + "_formal"), c)
    runs, target = data["runs"], data["target"]
    if runs.shape != (len(c["finite_seeds"]), target.size) or not np.array_equal(
            data["seeds"], c["finite_seeds"]):
        raise ValueError("Incomplete K histories.")
    center = runs.mean(axis=0)
    distance = np.linalg.norm(runs - target, axis=1)
    scale = np.linalg.norm(target)
    row = dict(mean_relative_error=distance.mean() / scale,
               relative_error_of_mean=np.linalg.norm(center - target) / scale,
               scatter_fraction=np.sum((runs - center) ** 2) / np.sum(distance ** 2))
    print("Largest-size K:", ", ".join(f"{k}={v:.4%}" for k, v in row.items()))
    return [row]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="Use the archived observations.")
    parser.add_argument("--only", nargs="+", choices=["equal-energy", "hooi", "covariance"])
    args = parser.parse_args()
    source = ROOT / ("reference_results" if args.reference else "results")
    out = ROOT / "results" / ("reference_tables" if args.reference else "tables")
    out.mkdir(parents=True, exist_ok=True)
    for name in args.only or ["equal-energy", "hooi", "covariance"]:
        if name == "equal-energy":
            rows = equal_energy(source / "tables")
            energy_trends(rows)
        elif name == "hooi":
            rows = hooi(source / "tables")
        else:
            rows = covariance(source)
        path = out / (name.replace("-", "_") + "_summary.csv")
        with path.open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        print("Wrote", path.relative_to(ROOT))


if __name__ == "__main__":
    main()
