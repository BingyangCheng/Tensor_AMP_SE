"""Reaggregate manuscript metrics without changing simulation checkpoints."""
from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path

import h5py
import numpy as np

from finite_size import load_finite_size

REPOSITORY = Path(__file__).resolve().parents[1]


def pooled_error(pairs):
    pairs = list(pairs)
    error = sum(float(np.sum((a - b) ** 2)) for a, b in pairs)
    energy = sum(float(np.sum(b ** 2)) for _, b in pairs)
    entries = sum(b.size for _, b in pairs)
    absolute = math.sqrt(error / len(pairs))
    relative = math.sqrt(error / energy) if energy > 1e-12 * entries else math.nan
    return relative, absolute, math.sqrt(energy / entries)


def matrix(file, reference):
    return np.asarray(file[reference], dtype=float).T


def save(output, name, rows):
    output.mkdir(parents=True, exist_ok=True)
    with (output / name).open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def finite_history(source):
    rows = []
    data = load_finite_size(source / 'raw', 'amp_M', 'amp_Q', 'se_M', 'se_Q')
    gammas = data['gammas']
    dimensions = data['dimension_sets']
    # M also stores X^(T+1). Pool only the times 0,...,T and one triangle of Q.
    modes, layers = data['se_M'].shape[2:4]
    keys = [('M', (n, t)) for n in range(modes) for t in range(layers - 1)]
    keys += [('Q', (n, t, s)) for n in range(modes)
             for t in range(layers - 1) for s in range(t + 1)]
    for g, gamma in enumerate(gammas):
        for size, dims in enumerate(dimensions):
            # Match the column-major sums used for the MATLAB reference matrices.
            targets = [np.asfortranarray(data['se_' + key][g, size][index])
                       for key, index in keys]
            for seed_index in range(len(data['seeds'])):
                pairs = [(np.asfortranarray(data['amp_' + key][g, size, seed_index][index]), target)
                         for (key, index), target in zip(keys, targets)]
                relative, absolute, reference_rms = pooled_error(pairs)
                rows.append(dict(gamma=float(gamma), size_index=size + 1,
                                 geometric_size=float(np.prod(dims) ** (1 / 3)),
                                 seed_index=seed_index + 1,
                                 pooled_overlap_error=relative,
                                 absolute_block_rms=absolute,
                                 reference_entry_rms=reference_rms))
    for gamma in gammas:
        values = [r['pooled_overlap_error'] for r in rows
                  if r['gamma'] == gamma and r['size_index'] == len(dimensions)]
        print('Largest-size pooled history:', gamma, np.mean(values))
    return rows


def separation_reference(source, times, modes):
    raw = source / 'raw/augmented_paper.mat'
    blocks = []
    if raw.is_file():
        with h5py.File(raw) as file:
            se = file['augmented_raw/se_full']
            for n in range(modes):
                for t in range(times):
                    for key, index in [('M', (t, n)), ('Q', (t, t, n)),
                                       ('Theta', (t, n)), ('K', (t, t, n))]:
                        blocks.append(matrix(file, se[key][index]))
    else:
        # The reference data store only the full-SE blocks needed here.
        payload = json.loads((source / 'raw/augmented_reference_moments.json').read_text())
        if payload['time_count'] != times or payload['mode_count'] != modes:
            raise ValueError('Off-Nishimori reference dimensions do not match the result table.')
        blocks = [np.asarray(block['value'], dtype=float) for block in payload['blocks']]
    energy = sum(float(np.sum(block * block)) for block in blocks)
    entries = sum(block.size for block in blocks)
    if energy <= 1e-12 * entries:
        raise ValueError('Near-zero separation reference: relative error is unavailable.')
    return math.sqrt(energy / times)


def separation(source):
    with (source / 'tables/augmented_paper.csv').open() as stream:
        raw = list(csv.DictReader(stream))
    times = max(int(row['time']) for row in raw) + 1
    modes = max(int(row['mode']) for row in raw)
    scale = separation_reference(source, times, modes)
    rows = []
    for seed in sorted({int(row['seed']) for row in raw}):
        for time in range(times):
            selected = [r for r in raw if int(r['seed']) == seed and int(r['time']) == time]
            if len(selected) != modes:
                raise ValueError('Incomplete or duplicate mode records in separation results.')
            row = dict(seed=seed, time=time, trajectory_scale=scale)
            for variant in ['full', 'reduced']:
                error = sum(float(r[f'{key}_error_{variant}']) ** 2
                            for r in selected for key in ['m', 'q', 'theta', 'k'])
                row[f'{variant}_error'] = math.sqrt(error) / scale
            rows.append(row)
    print('Off-Nishimori full-trajectory scale:', scale)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference', action='store_true', help='Use archived results instead of new simulations.')
    parser.add_argument('--only', nargs='+', choices=['finite-history', 'separation'])
    parser.add_argument('--output-dir', type=Path)
    args = parser.parse_args()
    source = REPOSITORY / ('reference_results' if args.reference else 'results')
    if args.output_dir is None:
        args.output_dir = REPOSITORY / 'results' / ('reference_tables' if args.reference else 'tables')
    if args.output_dir.resolve().is_relative_to((REPOSITORY / 'reference_results').resolve()):
        parser.error('Derived summaries must not overwrite reference_results.')
    jobs = {'finite-history': (finite_history, 'finite_size_pooled_paper.csv'),
            'separation': (separation, 'separation_pooled_paper.csv')}
    for name in args.only or jobs:
        run, filename = jobs[name]
        save(args.output_dir, filename, run(source))


if __name__ == '__main__':
    main()
