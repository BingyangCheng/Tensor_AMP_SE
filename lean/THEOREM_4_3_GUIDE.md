# Reading Theorem 4.3 in Lean

Start with [`AmpLean.nativeAMP_theorem_4_3`](AmpLean/NativeAMPTheorem43.lean#L13).
It proves fixed-horizon state evolution for the actual AMP recursion with empirical coefficients.
In the declaration, the arguments through `hinit` are the inputs. The definitions from `let H`
through `let x` construct the finite-system path and its SE target. The conclusions start at
`∀ n, PseudoLipschitzTwoRowLimit`.

## Assumption 4.2 and the model

Here `k` indexes a sequence of finite systems, not an AMP iteration. The iteration index is `t`.

| Manuscript assumption | Where to find it in the declaration |
| --- | --- |
| Fixed order $N\ge 3$ and fixed, positive mode-specific channel dimensions $P_n$ | `p` is $N$, with `hp : 3 ≤ p`. The finite, nonempty type `P n` indexes the channels of mode `n` and does not depend on `k`. |
| Proportional growth of the ambient dimensions | $I_n$ is `Fintype.card (I k n)`. `hR` says that their geometric mean, [`nativeCardinalityReference`](AmpLean/NativeCardinalityRegime.lean#L11), tends to infinity. `hc` and `hpos` say that $I_n/I\to c_n>0$. The identity $\prod_n c_n=1$ is derived, not assumed. |
| Fully observed Gaussian model with a known core and fixed noise level | The same deterministic real array `C` enters the observation and the update. `hν` gives $\nu>0$, and `nativeCardinalityNoiseScale` implements $\nu_I=\nu I^{N-1}$. Under the size-`k` probability law `μ k`, `hlaw` gives the entire tensor `G k` the i.i.d. standard Gaussian law. |
| Planted factors and initialization | `e k` is the pair $(A,X^0)$. `he` and `hG` give measurability. `hind` requires the **whole pair** to be independent of `G k`. It allows $X^0$ to depend on $A$. `hinit` gives convergence in probability of each mode's empirical joint row law to its deterministic second-moment law `η n` in $W_2$. |
| Fixed horizon, synchronous updates and regular row maps | `T` and `f` are fixed. [`nativeAMPStep`](AmpLean/NativeAMPRecursion.lean#L63) updates all modes from the same preceding state. `hf` supplies [`NativeSpectralRowMapRegular`](AmpLean/NativeOriginalRegularity.lean#L27) for $0\le t\le T$: the Appendix B bounds on the row map and its field Jacobian hold on bounded positive-semidefinite covariance inputs. The derivative is taken in the field argument with the covariance held fixed. The covariance may be singular. |

The manuscript also assumes i.i.d. planted rows within each mode, independence across modes,
and a planted moment of order greater than four. Lean does **not** infer these properties
from `hinit`. Its theorem does not need them separately once the joint empirical initialization
limit and independence from the Gaussian tensor are given.

## Equations (19)–(21)

Lean sets `H := T+1` because the update at $t=T$ still produces $X^{T+1}$.
[`nativeTrajectoryRow`](AmpLean/NativeTrajectoryRows.lean#L22) therefore contains one
planted row, its iterates $X^0,\ldots,X^{T+1}$ and its fields $B^0,\ldots,B^T$, all in the
**same mode and row**. The finite path is `z k ω`. Its field splits into the signal term, a
contraction of $G$, and the correction $-X_n^{t-1}\Omega_{n,I}^{t}$.
[`nativeAMPField_observation`](AmpLean/NativeAMPRecursion.lean#L132) identifies this with the
update using the observed tensor. The [SE row law](AmpLean/NativeOriginalPopulation.lean#L24)
`ρ n` is constructed from `η`, not supplied as an oracle hypothesis.

| Paper | Lean conclusion and how to read it |
| --- | --- |
| **(19)** Joint row law | The [first conclusion](AmpLean/NativeAMPTheorem43.lean#L49) uses [`PseudoLipschitzTwoRowLimit`](AmpLean/PseudoLipschitzRowLimit.lean#L13): for each fixed mode and each order-two pseudo-Lipschitz test, the empirical row average converges **in probability** to its integral under `ρ n`. The next conclusion also gives convergence of the empirical history law in $W_2$. |
| **(20)** Signal overlaps, iterate overlaps and covariance inputs | [`nativeAMPHistoryCoefficients`](AmpLean/NativeHistoryCoefficientLimits.lean#L19) contains $M^t$, all $Q^{s,t}$, and the single-time denoiser inputs $K^{t,t}$ for every mode. [The joint limit](AmpLean/NativeAMPTheorem43.lean#L53) has target `x`, the **population coefficient tuple**, not a factor iterate. $M$ and $K$ run through $T$; $Q$ includes both indices through $T+1$, covering the paper's range through $T$. |
| **(21)** Average denoiser Jacobians and Onsager reaction matrices | The same tuple contains $\bar J^t$ and $\Omega^t$. [`nativeAMPJacobian` and `nativeAMPReaction`](AmpLean/NativeAMPRecursion.lean#L37) use the previous field and covariance for the Jacobian and the mixed-time iterate overlaps $Q^{t-1,t}$ for the reaction. The paper takes $1\le t\le T$; the time-zero entries in Lean are zero. |

Equations (20) and (21) are not two separate Lean declarations.
[`nativeHistoryCoefficientError`](AmpLean/NativeHistoryCoefficientLimits.lean#L41) adds four
nonnegative terms: the maximum error for each of $M$, $Q$, and $K$, and the maximum of the
**sum** of the Jacobian and reaction errors at the same mode and time.
[Convergence of this error to zero](AmpLean/NativeAMPTheorem43.lean#L55) gives both displayed
bounds. The [remaining conclusions](AmpLean/NativeAMPTheorem43.lean#L57)
establish measurability of the finite-system rows, test averages, $W_2$ distance, coefficients,
and coefficient error.

## Why the tensor order matters

At order two, [a nonzero skew-symmetric input](AmpLean/SymmetrizedQueries.lean#L226)
vanishes under symmetrization. For $N\ge 3$, the repeated index identifies the
query, which gives [the bounds for orthonormal queries in Lemma D.2](AmpLean/SymmetrizedQueries.lean#L449).

For a fixed query stack $F$, [Lemma D.3](AmpLean/GramCoercivity.lean#L597) assumes
two-sided bounds on the eigenvalues of $F^\top F/d$ (`hFL`, `hFU`) and on the
interaction amplitudes (`hγ`). With fixed order and positive bounds independent
of $d$, the stacked response covariance has dimension-independent upper and
strictly positive lower bounds. These conditions apply to the auxiliary model.
[Removing the perturbations](AmpLean/SourceDegeneratePL2History.lean) allows
repeated queries and zero interactions in the original model.

## Removing the two perturbations

Equation (96) and the project page take the dimension limit at fixed positive
query dither $\delta$ and interaction fill $\epsilon$. They then send $\delta$
to zero followed by $\epsilon$. Lean takes the dimension limit first as well.
The [path comparison](AmpLean/SourceProjectedRowLimits.lean#L74) controls the
error for any two nonnegative sequences tending to zero. The
[row law proof](AmpLean/SourceDegeneratePL2History.lean#L64) uses the particular
choice $\delta_k=\epsilon_k=1/(k+1)$. Both arguments recover the original
row law.

## How to verify

From the directory containing this guide, run `bash scripts/verify.sh` to build
and inspect the main theorem, or `bash scripts/verify.sh full` to compare the
modular and standalone proofs. See the [setup instructions](README.md#verification)
for the pinned toolchain and the first-checkout dependency command.

The [recorded Lean transcript](evidence/axioms.txt) lists the main theorem’s
transitive axioms: `propext`, `Classical.choice`, and `Quot.sound`.
The commands check the Lean statement itself; the mapping to equations (19)–(21)
is explained above. They do not require or verify a copy of the manuscript.
