# Rigorous State Evolution for General-Core Asymmetric Multilinear AMP

**Accepted at ICLR 2027** · [Project page](https://bingyangcheng.github.io/tensor-amp/) · [arXiv:2612.32051](https://arxiv.org/abs/2612.32051) · [PDF](https://arxiv.org/pdf/2612.32051) · [Reproduction guide](docs/REPRODUCING.md) · [Lean proof](lean/README.md) · [Citation](#citation) · [Related work](#related-work)

Bingyang Cheng¹, Zhongtao Chen¹, Wei Zuo¹, Lei Cheng², Edmund Y. Lam¹, Yik-Chung WU¹

¹ The University of Hong Kong · ² Zhejiang University

This repository contains the numerical experiments and the Lean 4 proof of
Theorem 4.3. The theorem describes the joint history of approximate message
passing (AMP) iterates and fields at a fixed horizon for fully observed
Gaussian tensors with a known general core. The experiments compare state
evolution (SE) with finite tensors and use SE to select terminal readouts.

<details>
<summary>Paper abstract</summary>

State evolution (SE) provides an asymptotically exact finite-dimensional characterization of approximate message passing (AMP) dynamics in many high-dimensional inference problems. For asymmetric multilinear AMP, however, reusing the same Gaussian tensor across mode contractions and iterations creates dependencies that complicate both the Onsager correction and rigorous SE analysis. Existing tensor-AMP results do not directly cover general-core rectangular models with empirical covariance inputs and Onsager reaction matrices.

We derive matrix-valued maps from the core to describe the signal contribution and Gaussian covariance. Their derivatives factorize the Onsager reaction exactly at finite system size. We study fully observed Gaussian models of order at least three with a fixed known core and fixed channel dimensions that may differ across modes. For any fixed number of iterations, we prove SE for the joint empirical law of the planted rows and the histories of factor iterates and effective fields within each mode. The theorem allows initialization correlated with the planted factors but independent of the Gaussian disorder. The closed SE recursion tracks signal and iterate overlaps separately and does not require Bayes matching.

The proof combines a symmetric multi-species embedding and scalar-query serialization with Gaussian conditioning supported by quantitative bounds on the stacked-response covariance in an auxiliary regularized model. The joint law yields limits for representation statistics and simultaneous convergence of order-two pseudo-Lipschitz losses over fixed finite families of admissible recursions and independently fitted, frozen terminal readouts. Numerical experiments assess SE predictions for non-diagonal cores and covariance-dependent updates with unequal channel dimensions, and illustrate estimation gains from SE-calibrated terminal history readouts.

</details>

## Reproduce the paper from saved results

Run these commands from the repository root. Python 3.10 was used for the
paper. This workflow requires no MATLAB, GPU, PyTorch or external dataset.

```bash
python3.10 -m venv .venv
source .venv/bin/activate
python -m pip install -r python/requirements-figures.txt
python scripts/redraw_reference.py
python python/summarize_comparisons.py --reference
python python/summarize_paper_metrics.py --reference
```

The first script writes all 12 figures as PDF and PNG files in
`results/figures/`. The second recomputes the equal-energy comparison
(Figure 6), the paired Tucker benchmark (Table 3) and the unequal-channel
covariance decomposition (Appendix H.2). It prints the results and saves
CSV summaries in `results/reference_tables/`. The third reconstructs the
pooled trajectory errors from the saved statistics. The [finite-size archive](reference_results/raw/finite_size_paper.npz)
stores statistics for 450 AMP runs and 15 SE references as NumPy arrays.
See the [array layout](docs/REPRODUCING.md#finite-size-archive) to inspect individual runs.

At the largest size, matching core energy reduces the gap in mean history
error between the strongest and weakest couplings from 0.298 to 0.039.
For tensor reconstruction, the full-history readout has lower mean NMSE
than warm-start HOOI at the two higher noise levels and higher NMSE at both
lower levels. The readout uses the known core, while HOOI estimates it.

## Run new simulations

The [experiment guide](docs/REPRODUCING.md) maps figure and table numbers
to commands, seeds, inputs and outputs. MATLAB R2024b runs the tensor
simulations. The full Python environment also supports scoring the 64 frozen
maps with CPU float64 PyTorch.

```bash
python -m pip install -r requirements.txt
matlab -batch "setup_paths; run_all('configs/paper.json', 'finite_size')"
python python/summarize_paper_metrics.py --only finite-history
python python/redraw_paper_figures.py --only core-validation-main
```

This example recomputes Figure 1 over 450 trajectories. For interactive
MATLAB use, run `setup_paths;` once per session. On macOS, if MATLAB rejects
the `C.UTF-8` locale, prefix its command with `LC_ALL=C LANG=C`.

| Task | Starting point |
| --- | --- |
| Inspect the core maps, AMP recursion and joint SE | [MATLAB implementation](matlab/+iclrexp) |
| Run the experiments with the paper settings | [Experiment runners](matlab/experiments) and [configs](configs) |
| Compare core shapes at fixed energy | [Figure 6](matlab/experiments/run_equal_energy.m) |
| Compare the readout with two Tucker initializations | [Table 3](matlab/experiments/run_hooi_comparison.m) |
| Inspect the fixed candidate family and SE scoring | [Python implementation](python) and [frozen maps](python/exports) |
| Inspect reported observations and fitted readouts | [Reference results](reference_results) |

Rerunning Table 3 and the amino-acid illustration requires Tensor Toolbox.
Only the amino experiment uses external measurements. See
[third-party dependencies](docs/THIRD_PARTY.md) for setup and version details.

## Verify Theorem 4.3

The [reading guide](lean/THEOREM_4_3_GUIDE.md) connects Assumption 4.2 and
equations (19)–(21) to the [Lean declaration](lean/AmpLean/NativeAMPTheorem43.lean#L13).
Use Bash, Git, Python 3.9 or newer and Lean installed through elan.
Run the following from the repository root.

```bash
(cd lean && lake exe cache get && bash scripts/verify.sh)
```

The [Lean guide](lean/README.md) also describes how to check the standalone
proof and all recorded declarations. Proof verification is independent of
the experiments.

## Citation

```bibtex
@misc{cheng2026rigorous,
  title         = {Rigorous State Evolution for General-Core Asymmetric Multilinear {AMP}},
  author        = {Cheng, Bingyang and Chen, Zhongtao and Zuo, Wei and
                   Cheng, Lei and Lam, Edmund Y. and WU, Yik-Chung},
  year          = {2026},
  eprint        = {2612.32051},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LG},
  url           = {https://arxiv.org/abs/2612.32051}
}
```

Machine-readable citation metadata are available in [CITATION.cff](CITATION.cff).

## Related work

Our earlier work studied Bayesian CP decomposition with partially observed
tensors. The present paper proves fixed-horizon state evolution for fully
observed Gaussian tensors with a known general core.

### CP-GAMP · IEEE ICDM 2026

[Large-Scale Bayesian Tensor Reconstruction via Approximate Message Passing](https://arxiv.org/abs/2505.16305)
uses generalized AMP and expectation–maximization to estimate CP factors,
rank and noise power. [CP-GAMP code](https://github.com/BingyangCheng/CP-GAMP)

<details>
<summary>CP-GAMP BibTeX</summary>

```bibtex
@misc{cheng2026largescalebayesiantensorreconstruction,
  title         = {Large-Scale Bayesian Tensor Reconstruction via Approximate Message Passing},
  author        = {Bingyang Cheng and Zhongtao Chen and Yichen Jin and Hao Zhang and Chen Zhang and Edmund Y. Lam and Yik-Chung Wu},
  year          = {2026},
  eprint        = {2505.16305},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LG},
  doi           = {10.48550/arXiv.2505.16305},
  url           = {https://arxiv.org/abs/2505.16305}
}
```

</details>

### CP-RAMP · AAAI 2027

[Rank-Adaptive Bayesian Tensor Decomposition via Row-Wise Approximate Message Passing](https://arxiv.org/abs/2612.07427)
updates each factor row using the entries observed for that row and adapts
the rank by pruning components. [CP-RAMP code](https://github.com/BingyangCheng/CP-RAMP)

<details>
<summary>CP-RAMP BibTeX for the extended arXiv version</summary>

```bibtex
@misc{cheng2026rankadaptive,
  title         = {Rank-Adaptive Bayesian Tensor Decomposition via Row-Wise Approximate Message Passing},
  author        = {Bingyang Cheng and Zhongtao Chen and Chen Zhang and Wei-Bin Kou and Jingreng Lei and Edmund Y. Lam and Yik-Chung WU},
  year          = {2026},
  eprint        = {2612.07427},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LG},
  doi           = {10.48550/arXiv.2612.07427},
  url           = {https://arxiv.org/abs/2612.07427}
}
```

</details>

## License

The authors' code and Lean proofs are available under the [MIT License](LICENSE).
External libraries and the amino-acid dataset retain their own terms.
