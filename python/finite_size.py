"""Read the finite-size study from the release NPZ or a MATLAB v7.3 run."""

import argparse
from pathlib import Path

import h5py
import numpy as np


def _read_field(file, dataset):
    """Restore MATLAB axis order, including the axes of each cell's matrix."""
    if dataset.dtype.kind != "O":
        data = dataset[...].T
        if dataset.attrs["MATLAB_class"] == b"char":
            return "".join(map(chr, data.ravel()))
        return data.squeeze()

    cells = dataset[...].T
    values = None
    for index, ref in np.ndenumerate(cells):
        matrix = file[ref]
        if matrix.attrs.get("MATLAB_empty", False):
            continue
        if values is None:
            values = np.full(cells.shape + matrix.shape[::-1], np.nan)
        values[index] = matrix[...].T
    if values is None:
        raise ValueError(f"No populated cells in {dataset.name}")
    return values


def read_mat(path, fields=None):
    """Stack the original per-seed statistics without averaging or rounding."""
    with h5py.File(path, "r") as file:
        root = file["finite_raw"]
        gammas = root["gammas"][...].ravel()
        dimensions = root["dimension_sets"][...].T
        seeds = root["seeds"][...].ravel()
        blocks = root["by_gamma_size"][...].T
        if blocks.shape != (len(gammas), len(dimensions)):
            raise ValueError("Unexpected finite-size grid")
        data = dict(gammas=gammas, dimension_sets=dimensions, seeds=seeds)
        if fields is None:
            data["cores"] = np.stack([file[r][...].T for r in root["cores"][...].flat])
            data["config_path"] = _read_field(file, file["config_path"])

        schema = {}

        def add_record(prefix, record, index, shape):
            if prefix not in schema:
                schema[prefix] = tuple(record)
            if tuple(record) != schema[prefix]:
                raise ValueError(f"Inconsistent {prefix} fields at {index}")
            for name in schema[prefix]:
                key = f"{prefix}_{name}"
                if fields is not None and key not in fields:
                    continue
                value = np.asarray(_read_field(file, record[name]))
                if key not in data:
                    data[key] = np.empty(shape + value.shape, dtype=value.dtype)
                elif value.shape != data[key].shape[len(shape):] or value.dtype != data[key].dtype:
                    raise ValueError(f"Inconsistent matrix size or data type for {key} at {index}")
                data[key][index] = value

        for index, ref in np.ndenumerate(blocks):
            block = file[ref]
            add_record("se", block["se"], index, blocks.shape)
            runs = block["amp"][...].ravel()
            if len(runs) != len(seeds):
                raise ValueError(f"Incomplete seed list at {index}")
            for j, run in enumerate(runs):
                amp = file[run]
                if (amp["seed"][()].item() != seeds[j] or
                        not np.array_equal(amp["dimensions"][...].ravel(), dimensions[index[1]])):
                    raise ValueError(f"Unexpected seed or dimensions at {index}, run {j}")
                add_record("amp", amp, index + (j,), blocks.shape + (len(seeds),))
    return data


def load_finite_size(raw_dir, *fields):
    """Use a fresh MATLAB output when present, otherwise read the archive."""
    mat = raw_dir / "finite_size_paper.mat"
    if mat.is_file():
        return read_mat(mat, fields)
    with np.load(mat.with_suffix(".npz"), allow_pickle=False) as archive:
        keys = ("gammas", "dimension_sets", "seeds", *fields)
        return {key: archive[key] for key in keys}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Pack a finite-size MATLAB run as NumPy arrays.")
    parser.add_argument("source", type=Path, help="Path to finite_size_paper.mat")
    parser.add_argument("output", type=Path, help="New .npz file")
    args = parser.parse_args()
    if args.output.suffix != ".npz":
        parser.error("Output must be a .npz file.")
    arrays = read_mat(args.source)
    with args.output.open("xb") as output:
        np.savez_compressed(output, **arrays)
