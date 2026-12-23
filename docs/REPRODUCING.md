# Reproducing the experiments

Start at the [repository root](../README.md). The paper used MATLAB R2024b
Update 3 and Python 3.10.12 on a 12-core Apple M2 Pro with 16 GB of memory.
Timings and floating-point rounding depend on the platform. Each MATLAB
batch command registers the paths for that session with `setup_paths`.

## Figures and tables from saved results

Install `python/requirements-figures.txt` in a Python environment and run

```bash
python scripts/redraw_reference.py
python python/summarize_comparisons.py --reference
python python/summarize_paper_metrics.py --reference
```

The scripts read the saved observations in `reference_results/` and the
fixed maps in `python/exports/`. They write PDF and PNG figures to
`results/figures/` and derived tables to `results/reference_tables/`.
MATLAB writes tables and checkpoints under `results/`. The Python scoring
pipeline also writes to `python/results/` and regenerates two files in
`python/exports/`. Keep a separate checkout for fresh simulations if you
want to compare the two sets of scores and figures side by side.

| Figure | Content | Output filename before extension |
| --- | --- | --- |
| 1 | Coefficients and history-overlap errors | `core_validation_main_paper` |
| 2 | Terminal readouts across noise levels | `history_readout_main` |
| 3 | Reaction substitutes | `reaction_substitutes_appendix_paper` |
| 4 | Off-Nishimori separation and diagnostics | `theory_core_paper` |
| 5 | Strong-core finite-size extension | `strong_core_stress_paper` |
| 6 | Original and equal-energy cores | `equal_energy_comparison` |
| 7 | Unequal-channel factor MSE | `unequal_gaussian_mse_trajectory` |
| 8 | Reaction-only timings | `reaction_factorization_reaction_factorization_confirmatory` |
| 9 | Representation calibration | `representation_calibration_main_representation` |
| 10 | Frozen-map selection | `surrogate_selection_main` |
| 11 | Local zero-overlap calculation | `local_stability_paper` |
| 12 | Fourth-order validation | `order_four_paper` |

| Table | Record or calculation |
| --- | --- |
| 1, 4 | Theoretical comparisons and identities in the paper |
| 2 | [Unequal-channel statistics](../reference_results/tables/unequal_gaussian_mmse_formal_summary.csv), rows M, Q, K, J and Omega |
| 3 | [Paired tensor losses](../reference_results/tables/hooi_seeds.csv) aggregated into `hooi_summary.csv` |
| 5 | [Trajectory settings](../configs/paper.json) and [unequal channels](../configs/unequal_gaussian_mmse.json) |
| 6 | [Representation](../configs/representation.json), [readout](../reference_results/low_nu_history_readout/configuration.json) and [ranking](../python/configs) settings |
| 7, 8 | [Fixed-map noise sweep](../reference_results/low_nu_history_readout), [empirical losses and held-out SE predictions](#reading-tables-7-and-8) |
| 9 | [Noise-specific maps](../reference_results/history_readout), separate from the fixed-map sweep |
| 10 | [Ranking at 0.5](../reference_results/python/surrogate_ranking_analysis.json) and [ranking at 0.6](../reference_results/python/surrogate_ranking_nu06_analysis.json), per-size metrics |
| 11, 12 | [Amino settings](../configs/amino_cpamp_vs_als_shared_stop.json) and [paired outcomes](../reference_results/tables/amino_shared_stop_paper_summary.csv) |

In Tables 7–9, S, M and L correspond to `finite/size_1_summary.json` through
`finite/size_3_summary.json` under each noise directory. The saved method indices
are one-based. Use `method_names` for calibrated initialization and the raw final
iterate. The selected readout indices are `first_field_index` for the initialization
and first field `[X0,B0]`, and `full_history_index` for `[X0,B0,B1,B2,B3]`.
Table 10 expresses relative regret as a percentage.

### Finite-size archive

[finite_size_paper.npz](../reference_results/raw/finite_size_paper.npz)
contains the per-run statistics for Figures 1 and 5 and the original-core
baseline for Figure 6. The [configuration](../reference_results/raw/config_paper.json)
specifies the grid and simulation settings. The archive preserves the
double-precision matrices for all 450 AMP runs and 15 SE references.

```python
import numpy as np

with np.load("reference_results/raw/finite_size_paper.npz", allow_pickle=False) as data:
    print(data["gammas"], data["dimension_sets"], data["seeds"])
    # Figure 1, mode 1, gamma = 0.7, largest size, all 30 seeds.
    omega = data["amp_Omega"][1, -1, :, 0, :, 0, 1]
    print(omega.mean(axis=0), data["se_Omega"][1, -1, 0, :, 0, 1])
```

AMP arrays start with the gamma, size and seed axes. SE arrays omit the
seed axis. For matrix histories the remaining axes are mode, time index
or indices, row and column. For example, `amp_Q[g, i, j, n, s, t]` is
the 2 × 2 overlap for mode `n` at times `s` and `t` (zero-based indexing).
The uncomputed off-diagonal time blocks of `amp_K` and the initial slots
of `amp_J` and `se_J` contain NaN, corresponding to empty MATLAB cells.

Fresh runs write `results/raw/finite_size_paper.mat`. The Python scripts
read that file directly when present in the input directory. To create a
compressed copy from an existing run, choose a new output filename and run

```bash
python python/finite_size.py results/raw/finite_size_paper.mat results/raw/finite_size_paper.npz
```

## Figures 1, 3–5 and Table 5

```bash
matlab -batch "setup_paths; run_all('configs/paper.json')"
matlab -batch "setup_paths; run_large_strong_core('configs/large_strong_core.json')"
python python/summarize_paper_metrics.py
matlab -batch "setup_paths; summarize_results('configs/paper.json')"
python python/redraw_paper_figures.py --only core-validation-main reaction-substitutes-appendix theory-core-appendix strong-core
```

For Figure 1 alone, use the finite-size stage.

```bash
matlab -batch "setup_paths; run_all('configs/paper.json', 'finite_size')"
python python/summarize_paper_metrics.py --only finite-history
python python/redraw_paper_figures.py --only core-validation-main
```

The finite-size study uses all 30 seeds in `paper.json`. The Python summary
pools squared discrepancies and reference energies before division and writes
`finite_size_pooled_paper.csv` and `separation_pooled_paper.csv`.
The off-Nishimori archive includes the required full-SE moment blocks in a
compact JSON projection. A new simulation instead supplies its own SE MAT file.

The fixed off-Nishimori/reaction settings were selected on separate seeds.
Their complete ranking tables and selected-candidate records are included.
These optional commands repeat the searches.

```bash
matlab -batch "setup_paths; search_augmented_setting('configs/augmented_search.json')"
matlab -batch "setup_paths; search_reaction_setting('configs/reaction_search.json')"
```

## Figure 6 and Appendix H.1.1

For a fresh comparison, generate the Figure 1 baseline first. Skip the first
two lines if `results/tables/finite_size_pooled_paper.csv` already contains
the 450 original-core observations.

```bash
matlab -singleCompThread -batch "setup_paths; run_all('configs/paper.json', 'finite_size')"
python python/summarize_paper_metrics.py --only finite-history
matlab -singleCompThread -batch "setup_paths; run_equal_energy"
python python/summarize_comparisons.py --only equal-energy
python python/redraw_paper_figures.py --only equal-energy
```

Each core is rescaled to squared Frobenius norm 3.47 in the signal, AMP
and SE. The gamma 0.7 core is unchanged. The baseline and control share
seeds 371–400 in the order specified by `paper.json`. For each of the
15 shape–size combinations, the MC-SE references use 120,000 rows per
mode with seeds 501–515 and 10501–10515 respectively.

The two panels show means and one standard error across 30 pooled relative
errors. The summary fits a slope to log mean error against log geometric
size for each shape. For the scatter fraction it first sums squared errors
across the six time groups in `equal_energy_time.csv`. At the largest
size the equal-energy mean errors are 0.271, 0.285 and 0.310.

## Figure 2 and Tables 7–9

The frozen candidate exports are already present, so surrogate rescoring is
not a prerequisite.

```bash
matlab -batch "setup_paths; run_low_nu_history_readout('all')"
python python/plot_history_readout_paper.py
matlab -batch "setup_paths; run_history_readout('all')"
```

The first runner uses noise coefficients 0.05, 0.1, 0.2, 0.5 and the same
base map ID 11. The second is the separate 0.5/0.6 experiment with base maps
11/33. The two 0.5 datasets use different finite seeds and are analyzed separately.

Within each runner, fitting, independent scoring and held-out SE prediction
finish before finite evaluation. Readouts remain fixed across the three sizes.
Stages `fit` and `evaluate` support resuming. Existing MAT checkpoints under
`results/low_nu_history_readout/` and `results/history_readout/` are reused.
An `evaluate` call also builds missing fitting/reference checkpoints.
Use a fresh extraction for a from-scratch run. The archived JSON files are
never used as completed simulation checkpoints.

Both studies use order three, two channels per mode, `gamma=0.7`, `T=3`,
and dimensions `(48,60,72)`, `(72,90,108)`, `(120,150,180)`. The initialization
is `X0=A*P+0.5*E`, with `P=[[0.60,0.20],[-0.15,0.40]]`.
The feature sets are `X0`, `[X0,B0]`, and `[X0,B0,B1,B2,B3]`, each with ridge
strengths `0.001, 0.01, 0.1, 1`. No intercept is fitted. Loss is averaged over
rows within modes and then over channels.

| Sampling stage | Fixed base map, noises ordered `0.5,0.2,0.1,0.05` | Additional base maps, noises ordered `0.5,0.6` |
| --- | --- | --- |
| Fit: 100,000 SE rows/mode | 62001–62004, one seed per noise | 61001–61002 |
| Score: 65,536 rows/mode, two seeds per noise | 62101–62108, consecutive pairs | 61101–61104, consecutive pairs |
| Held-out prediction: 120,000 rows/mode, two seeds per noise | 62201–62208, consecutive pairs | 61201–61204, consecutive pairs |
| Paired finite evaluation at every size/noise | 62301–62330 | 61301–61330 |

The lowest average scoring loss selects a ridge within each feature set and
an overall readout. Ties use feature order and ascending ridge. All fitted
matrices are frozen before finite evaluation. The same matrix is used at
every size for its noise setting. Raw initialization, calibrated initialization,
the raw final iterate and an analytic first-field readout remain comparators.
The complete settings, frozen matrices and aggregate results are recorded in the
two corresponding `reference_results/` directories.

### Reading Tables 7 and 8

For each noise level, open the corresponding directory under
`reference_results/low_nu_history_readout/`. The files in `finite/` give
the empirical means and standard errors for S, M and L. The last column
of each table averages two independent held-out SE predictions and is
shared across the three sizes.

| Table | Empirical mean and standard error in `finite/size_*_summary.json` | Last column in `reference_checks.json` |
| --- | --- | --- |
| 7, factor MSE | `mean_mse`, `mse_standard_error` | `factor_mse` |
| 8, tensor NMSE | `mean_tensor_nmse`, `tensor_standard_error` | `tensor_nmse` |

Use `full_history_index` from the finite summary to select the last column.
For example, at `nu = 0.05` the [large-size summary](../reference_results/low_nu_history_readout/noise_005/finite/size_3_summary.json)
gives index 13. With zero-based Python indexing, read `tensor_nmse[12]`
from [`reference_checks.json`](../reference_results/low_nu_history_readout/noise_005/reference_checks.json).
This gives the Table 8 prediction of 0.159, compared with the empirical
mean of 0.231. The finite summary's `se_prediction` contains only the
factor MSE predictions for Table 7.

## Table 3 and Appendix H.5.5

Install [Tensor Toolbox](THIRD_PARTY.md) to rerun the paired comparison.
The default runner uses the saved readout weights and the SE-selected index
from `reference_results/low_nu_history_readout/`. It regenerates each noisy
observation, runs AMP and fits both Tucker estimators on that observation.
It runs independently of the equal-energy study and needs no MATLAB checkpoints.

```bash
matlab -singleCompThread -batch "setup_paths; run_hooi_comparison"
python python/summarize_comparisons.py --only hooi
```

To refit the readouts from scratch in a clean checkout, run

```bash
matlab -singleCompThread -batch "setup_paths; run_low_nu_history_readout('fit'); run_hooi_comparison('results')"
python python/summarize_comparisons.py --only hooi
```

For each of four noise levels, the 30 seeds 62301–62330 generate tensors of
size (120,150,180). Both HOOI fits estimate a rank-(2,2,2) Tucker model.
The spectral start uses the leading mode singular vectors. The warm start
uses the column spaces of AMP's initial factors. HOOI stops when the absolute
change in fit falls below 1e-6 after at least two sweeps, with a cap of 100.
The readout uses the known core. The summary averages clean-tensor NMSE
across the paired seeds. All 240 reported HOOI fits stopped within 32 sweeps.

## Figures 7–9, 11–12 and Table 2

```bash
matlab -batch "setup_paths; run_unequal_covariance('formal', 'configs/unequal_gaussian_mmse.json')"
python python/summarize_comparisons.py --only covariance
python python/redraw_paper_figures.py --only unequal-gaussian-mse

matlab -batch "setup_paths; run_reaction_factorization('configs/reaction_factorization_confirmatory.json')"
python python/redraw_paper_figures.py --only reaction-factorization

matlab -batch "setup_paths; run_representation_dynamics('configs/representation.json')"
python python/redraw_paper_figures.py --only representation

matlab -batch "setup_paths; run_local_stability('configs/local_stability.json')"
matlab -batch "setup_paths; run_order_four('configs/order_four.json')"
python python/redraw_paper_figures.py --only local-stability order-four
```

The unequal-channel and large-core runners resume existing checkpoints.
The unequal-channel Gaussian study uses all seeds 22201–22230, matched
initial overlap 0.6, deterministic moment SE, and two independent MC-SE
references (seeds 22101 and 22102, 120,000 rows per mode). Its plot checks the
actual seed set, not only the number of rows.

### Covariance decomposition in Appendix H.2

The covariance summary stacks the entries of K for each mode and time pair
`0 <= s <= t <= 3` at the largest size. Each run contributes a vector of 290
entries. Let `x_i` denote one vector, `xbar` their mean and `k` the deterministic
SE target. The three reported quantities are

- `mean_i ||x_i - k|| / ||k||`, which gives 39.0% (Table 2).
- `||xbar - k|| / ||k||`, which gives 6.46%.
- `sum_i ||x_i - xbar||² / sum_i ||x_i - k||²`, which gives 98.4%.

The reference command uses the ordered seed list, target and unaveraged
vectors in `reference_results/raw/unequal_covariance.npz` (arrays `seeds`,
`target` and `runs`). The vectors concatenate blocks in order of increasing
`t`, then `s`, then mode, with MATLAB column-major order within each block.
A new run reads the K blocks directly from the MATLAB v7.3 histories and
`exact_se.mat`.

### Reaction and representation settings

The reaction benchmark uses five sizes from `(24,30,36)` to `(120,150,180)`,
`gamma=0.7`, `nu=0.6`, and seeds 4201–4212. Each paired timing uses four
warmups and twenty repetitions, with three calls per timing batch. It measures
the reaction calculation only. Timings vary with hardware and threading.

The representation experiment uses only the exact mixed-time reaction, the
five sizes in `representation.json`, twelve seeds (9511–9522), and a primary
SE reference with 120,000 rows per mode and seed 9501. Top-CCA error is absolute.
Probe-risk error is relative to the SE risk. Valid errors are averaged within
each finite seed before the across-seed mean and standard error are computed.

## Figure 10 and Table 10

### Model and candidate family

The formal study uses order `N=3`, channel dimensions `(2,2,2)`, mixed-core
parameter `gamma=0.7`, horizon `T=3`, and the exact mixed-time reaction.
Initialization is `X_n^0 = A_n P + 0.5 E_n`, with
`P = [[0.60,0.20],[-0.15,0.40]]` and independent standard Gaussian `E_n`.
The two settings differ only in observation-noise coefficient `nu=0.5` or
`nu=0.6`. Finite mode sizes are `(48,60,72)`, `(72,90,108)`, and
`(120,150,180)` in both settings.

Each candidate is `f(b) = a * tanh(b W)`, with one `2 x 2` matrix `W` and
scalar amplitude `a` shared across all modes and iterations. Seed `11001`
draws 64 maps. The four matrix entries are independently uniform on `[-1,1]`,
and the amplitude is uniform on `[0.55,1.75]`. Both noise settings reuse the
same ordered panel. The maps are neither trained nor removed after scoring.

The loss averages squared error over rows within each mode, then divides
the sum of those modewise errors by the total channel dimension (six).
`loss = sum_n(||X_n^4 - A_n||_F^2 / I_n) / 6`.
SE uses the corresponding population row expectation. The finite tensors
are shared across candidates at each size and seed. Repeated candidate
evaluations are not independent tensor realizations.

### Independent samples and reported statistics

| Stage | Rows per mode | Seeds at `nu=0.5` | Seeds at `nu=0.6` |
| --- | --- | --- | --- |
| Python SE scoring | 65,536 | 11101–11103 | 12101–12103 |
| Independent MATLAB SE reference | 120,000 | 11151–11153 | 12151–12153 |
| Finite evaluation at each of three sizes | As listed above | 11201–11208 | 12201–12208 |
| Candidate bootstrap, 5,000 resamples | Not applicable | 11301 | 12301 |

Candidate generation, SE scoring, MATLAB references and finite evaluation
use disjoint seeds. The two noise settings also have disjoint evaluation
and bootstrap seeds. Only the candidate-generation seed is intentionally
reused. Python SE scores determine which map is selected. The independent
MATLAB SE estimates measure cross-language agreement.

At each size, and after averaging each candidate's finite loss over sizes,
the analysis reports Pearson and Spearman correlations, 95% candidate-bootstrap
intervals, top-eight overlap with its hypergeometric chance probability, and
the finite-loss rank and relative regret of the SE-selected map. These are
fixed-family, fixed-setting comparisons. They do not establish uniform SE or
parameter transfer between noise settings.

### Running the pipeline

Install the full Python environment from `requirements.txt`. Run both
noise settings in order, keeping the generated maps paired with the
corresponding finite-system summaries.

```bash
python python/run_surrogate_ranking_validation.py --config python/configs/surrogate_ranking.json
matlab -batch "setup_paths; run_frozen_map_deployment('python/exports/frozen_map_deployment_surrogate_ranking.json')"
python python/analyze_surrogate_ranking_validation.py --config python/configs/surrogate_ranking.json
python python/run_surrogate_ranking_validation.py --config python/configs/surrogate_ranking_nu06.json
matlab -batch "setup_paths; run_frozen_map_deployment('python/exports/frozen_map_deployment_surrogate_ranking_nu06.json')"
python python/analyze_surrogate_ranking_validation.py --config python/configs/surrogate_ranking_nu06.json
```

The generator deterministically recreates the same candidate maps but replaces
the export's Monte Carlo scores. Keep the shipped export in a separate checkout
if comparing original and rerun scores. The two noise settings share candidate
weights and use disjoint SE/deployment validation seeds.

After both runs, draw Figure 10.

```bash
python python/redraw_paper_figures.py --only surrogate-selection-main
```

`python/differentiable_se/inference.py` provides model loading and forward
scoring. The shared model and CPU float64/PSD settings are in
`python/configs/surrogate_model.json`. The candidate maps remain fixed
throughout scoring.

## Tables 11–12 and the amino-acid illustration

Follow [THIRD_PARTY.md](THIRD_PARTY.md) to put Tensor Toolbox on the
MATLAB path and the dataset at `data/amino.mat`. Then run

```bash
matlab -batch "setup_paths; run_amino_cpamp_vs_als('configs/amino_cpamp_vs_als_shared_stop.json')"
```

Alternatively set `TENSOR_TOOLBOX_PATH` and `AMINO_DATA_PATH` locally. These
paths are not written into the experiment's saved metadata. Both methods use
two paired starts, selection by observed-tensor residual, and runtime charged
for both starts. No filtered-seed run is included.

In this fluorescence experiment, CP-AMP updates modes 1, 2 and 3 in sequence.
Each mode uses the updated factors for earlier modes and the previous
sweep's factors for later modes. The first five sweeps omit the Onsager
correction. The [configuration](../configs/amino_cpamp_vs_als_shared_stop.json)
sets `onsager_start_iter` to 5, and the [implementation](../matlab/amino_support/run_cp_ramp_complete.m)
applies the correction when `iteration > onsager_start_iter`, starting in
sweep 6. The synthetic AMP experiments use synchronous updates.

Both methods stop at the first complete sweep from iteration 10 whose
squared reconstruction change, divided by the previous reconstruction's
squared norm plus `1e-10`, is at most `1e-6`, with a 1,000-sweep limit.
The shared calculation accounts for AMP's internal tensor scaling.
The runner also calls `summarize_amino_results` to produce
`amino_shared_stop_paper_summary.csv`. NMSE and matched correlation describe
the selected fit, while runtime and iteration counts sum both starts. The
paper's uncertainty is one sample standard deviation across 20 noisy tensors.
The clean-tensor rank-three ALS reference remains a separate fit using
Tensor Toolbox's native fit-change criterion.

The original fast Khatri-Rao wrapper depended on a restricted third-party
distribution. This copy uses an independent array implementation with the
same reverse-mode ordering. The noisy-data ALS comparison uses an independent
implementation of the normal equations and the Tensor Toolbox 2.5 sweep
normalization, with the common stopping monitor. Tensor Toolbox provides
MTTKRP, tensor classes and the separate clean-tensor CP-ALS reference.
These implementation substitutions can change timings, so archived timings
remain the record of the reported run, not timings of this release copy.
