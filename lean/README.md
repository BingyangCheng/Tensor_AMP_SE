# Lean verification of Theorem 4.3

The entry point is [`AmpLean.nativeAMP_theorem_4_3`](AmpLean/NativeAMPTheorem43.lean#L13).
The [English reading guide](THEOREM_4_3_GUIDE.md) maps Assumption 4.2 and
equations (19)–(21) to the declaration. It covers the fixed-horizon joint row
law of the actual AMP iterates and fields, and convergence of the empirical
coefficients.

## Verification

Use Bash, Python 3.9 or newer, Git, and Lean installed through elan. Run from the
repository root:

```sh
cd lean
lake exe cache get         # first checkout: fetch the pinned dependencies and mathlib cache
bash scripts/verify.sh     # build Theorem 4.3 and check its transitive axioms
```

The project pins Lean and mathlib to **v4.19.0**. Use the checked-in
`lake-manifest.json`; there is no need to run `lake update`.
No manuscript file, experiment data, or machine-specific path is required.

For the full check, run the following **from the same directory**:

```sh
bash scripts/verify.sh full
```

This builds [all 351 modules](AmpLean.lean), checks the 1,619 declarations in
[`TrustCheck.lean`](AmpLean/TrustCheck.lean), and independently checks the
[single-file proof](standalone/TensorAMP.lean) against mathlib. The two lists
of axiom dependencies must agree and use only `propext`, `Classical.choice`,
and `Quot.sound`. The full check takes longer than the theorem-only command.
Both modes first check that the modular and single-file sources are in sync.
Verification logs go to `.lake/verification/`.

The [recorded axiom output](evidence/axioms.txt) lists the dependencies of
each declaration in the modular proof.
