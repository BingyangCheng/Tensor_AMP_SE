import AmpLean.GaussianLabelTensor
import AmpLean.SourceCorrectedStability
import AmpLean.SourceFillContinuity

/-! Common-G stability of the square-root amplitude fill used by the actual
regularized source theorem. The coupling here is specified pointwise; equality
of the additive-fill marginal law is not used to assert a joint coupling. -/

namespace AmpLean

theorem sameDegreeFillAmplitudes_error {J : Type*}
    (γ : J → ℝ) (hγ : ∀ j, 0 ≤ γ j) (ε τ : ℝ) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (j : J) :
    |γ j-sameDegreeFillAmplitudes γ ε τ j| ≤ Real.sqrt (ε*τ) := by
  have hl : γ j ≤ sameDegreeFillAmplitudes γ ε τ j := by
    have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hε hτ) :
      (γ j)^2 ≤ (γ j)^2+ε*τ)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hγ j), sameDegreeFillAmplitudes] using h
  have hu : sameDegreeFillAmplitudes γ ε τ j ≤ γ j+Real.sqrt (ε*τ) := by
    unfold sameDegreeFillAmplitudes
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg (hγ j) (Real.sqrt_nonneg _)
    · nlinarith [Real.sq_sqrt (mul_nonneg hε hτ), mul_nonneg (hγ j) (Real.sqrt_nonneg (ε*τ))]
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem sameDegreeFillAmplitudes_upper {J : Type*}
    (γ : J → ℝ) (hγ : ∀ j, 0 ≤ γ j) (a : ℝ) (ha : ∀ j, γ j ≤ a)
    (ε τ : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ : 0 ≤ τ) (j : J) :
    |sameDegreeFillAmplitudes γ ε τ j| ≤ a+Real.sqrt τ := by
  have hd := sameDegreeFillAmplitudes_error γ hγ ε τ hε hτ j
  have he : Real.sqrt (ε*τ) ≤ Real.sqrt τ :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonneg (show 0 ≤ sameDegreeFillAmplitudes γ ε τ j from Real.sqrt_nonneg _)]
  have h := (abs_le.mp hd).1
  linarith [ha j]

/-- One label event bounds the original, filled, and difference tensors,
simultaneously for every 0 ≤ ε ≤ 1. -/
theorem labelTensorGood_fill_bounds
    {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J] {p : ℕ}
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (hγ : ∀ j, 0 ≤ γ j) (a : ℝ) (ha : 0 ≤ a) (hga : ∀ j, γ j ≤ a)
    (L ε τ : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ : 0 ≤ τ)
    (hgood : G ∈ labelTensorGood κ L) :
    ‖orderedTensorForm (fun w => γ (κ w)*G w)‖ ≤
        ((Fintype.card J : ℝ)*a*L) * Real.sqrt (Fintype.card D : ℝ) ∧
    ‖orderedTensorForm (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)*G w)‖ ≤
        ((Fintype.card J : ℝ)*(a+Real.sqrt τ)*L) * Real.sqrt (Fintype.card D : ℝ) ∧
    ‖orderedTensorForm (fun w => (γ (κ w)-sameDegreeFillAmplitudes γ ε τ (κ w))*G w)‖ ≤
        ((Fintype.card J : ℝ)*Real.sqrt (ε*τ)*L) * Real.sqrt (Fintype.card D : ℝ) := by
  exact ⟨orderedTensorForm_label_bound κ γ G L a ha
      (fun j => by simpa only [abs_of_nonneg (hγ j)] using hga j) hgood,
    orderedTensorForm_label_bound κ (sameDegreeFillAmplitudes γ ε τ) G L (a+Real.sqrt τ)
      (by positivity) (sameDegreeFillAmplitudes_upper γ hγ a hga ε τ hε hε1 hτ) hgood,
    orderedTensorForm_label_bound κ (fun j => γ j-sameDegreeFillAmplitudes γ ε τ j) G
      L (Real.sqrt (ε*τ)) (Real.sqrt_nonneg _) (sameDegreeFillAmplitudes_error γ hγ ε τ hε hτ) hgood⟩

/-- Actual Onsager-corrected responses on the common Gaussian event.
The fill error is O(sqrt(ετ)); the other errors are the current query,
old queries, and the finite reaction table. -/
theorem sourceFilledCorrectedResponse_sub_bound
    {Θ D S J : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype J] [DecidableEq J] {p : ℕ}
    (hp : 0 < p) (f f' : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (hγ : ∀ j, 0 ≤ γ j) (a : ℝ) (ha : 0 ≤ a) (hga : ∀ j, γ j ≤ a)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t)
    (R L B ρ ε τ : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ : 0 ≤ τ)
    (hf : ‖sourceNormalizedVector (f t θ)‖ ≤ R)
    (hf' : ‖sourceNormalizedVector (f' t θ')‖ ≤ R)
    (hgood : G ∈ labelTensorGood κ L)
    (hβ : ∀ r s, |β t r s| ≤ B) (hβdiff : ∀ r s, |β t r s-β' t r s| ≤ ρ) :
    ‖sourceNormalizedVector
      (sourceCorrectedResponse f σ β (fun w => γ (κ w)) G t θ -
        sourceCorrectedResponse f' σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G t θ')‖ ≤
      ((p : ℝ)^2 * ((Fintype.card J : ℝ)*a*L) * (max R 1)^(p-1)) *
          ‖sourceNormalizedVector (f t θ-f' t θ')‖ +
        (p : ℝ) * ((Fintype.card J : ℝ)*Real.sqrt (ε*τ)*L) * R^(p-1) +
        (B * ∑ r, ‖sourceNormalizedVector
            ((fun i => sourceHistoryQueries f t θ i r) - (fun i => sourceHistoryQueries f' t θ' i r))‖ +
          ρ * ∑ r, ‖sourceNormalizedVector (fun i => sourceHistoryQueries f' t θ' i r)‖) := by
  have hb := labelTensorGood_fill_bounds κ γ G hγ a ha hga L ε τ hε hε1 hτ hgood
  exact sourceCorrectedResponse_sub_bound hp f f' σ β β'
    (fun w => γ (κ w)) (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G t θ θ'
    R ((Fintype.card J : ℝ)*a*L) ((Fintype.card J : ℝ)*Real.sqrt (ε*τ)*L)
    B ρ (by positivity) hB hρ hf hf' hb.1 hb.2.2 hβ hβdiff

end AmpLean
