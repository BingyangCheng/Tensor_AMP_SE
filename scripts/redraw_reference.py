#!/usr/bin/env python3
"""Plot immutable paper artifacts, without populating experiment checkpoints."""
from pathlib import Path
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
os.environ.setdefault('MPLCONFIGDIR', str(ROOT / '.matplotlib'))
sys.path.insert(0, str(ROOT / 'python'))
import redraw_paper_figures as figures
import plot_history_readout_paper as history

TARGETS = ['core-validation-main', 'reaction-substitutes-appendix',
           'theory-core-appendix', 'strong-core', 'equal-energy', 'unequal-gaussian-mse',
           'reaction-factorization', 'representation', 'surrogate-selection-main', 'local-stability', 'order-four']

def main():
    import tempfile
    import shutil
    # One plotting function writes a derived table. Use a temporary copy of
    # the reference tables so no archived observations can be overwritten.
    with tempfile.TemporaryDirectory(prefix='tensor-amp-tables-') as folder:
        tables = Path(folder) / 'tables'
        shutil.copytree(ROOT / 'reference_results/tables', tables)
        figures.TABLE_ROOT = tables
        figures.RAW_ROOT = ROOT / 'reference_results/raw'
        figures.configure_matplotlib()
        for target in TARGETS:
            figures.FIGURE_BUILDERS[target]()
            print(f'Redrew {target}', flush=True)
        output = ROOT / 'results/reference_tables'
        output.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(tables / 'surrogate_selection_baselines.csv',
                        output / 'surrogate_selection_baselines.csv')
    history.DATA = ROOT / 'reference_results/low_nu_history_readout'
    history.main()
    print('Redrew history_readout_main; outputs are in results/figures/')

if __name__ == '__main__':
    main()
