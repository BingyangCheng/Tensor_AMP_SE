import AmpLean.SourceFiniteControls
import AmpLean.SourceFilledPathComparison

/-! A common static-norm and Gaussian-label event controls both complete
paths and their discrepancy. The resulting probability bound is uniform in
the fill and dither parameters once the finite reaction tables are bounded. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2000000

noncomputable def sourceRegularizationError (p m T : ℕ)
    (a L B K E Z τ ε δ ρ : ℝ) : ℝ :=
  let R := sourcePathRadius p ((m : ℝ)*(a+Real.sqrt τ)*L) B K E Z T
  let A := (p : ℝ)^2*((m : ℝ)*a*L)*(max R 1)^(p-1)
  let F := (p : ℝ)*((m : ℝ)*Real.sqrt (ε*τ)*L)*R^(p-1)
  sourcePathErrorRadius (1+K*(1+A)+B) ((1+A)*Real.sqrt δ*E+F+ρ*R) T

theorem sourceRegularizationError_tendsto_zero (p m T : ℕ)
    (a L B E Z τ : ℝ) (K : ℝ≥0) (ε δ ρ : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => sourceRegularizationError p m T a L B K E Z τ (ε k) (δ k) (ρ k))
      atTop (𝓝 0) := by
  simpa only [sourceRegularizationError, Fintype.card_fin] using
    sourceFilledPath_error_scale_tendsto_zero p (Fin m) a L
      (sourcePathRadius p ((m : ℝ)*(a+Real.sqrt τ)*L) B K E Z T)
      E τ K B ε δ ρ hε hδ hρ T

section Coupling
variable {Θ D S J : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype J] [DecidableEq J]
    [∀ s, Fintype (C s)] {p : ℕ}
    (hp : 0 < p) (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (δ ε τ : ℝ)
    (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ)
    (hγ : ∀ j, 0 ≤ γ j) (a : ℝ) (ha : 0 ≤ a) (hga : ∀ j, γ j ≤ a)
    (K : ℝ≥0) (L B E Z ρ : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hτ : 0 ≤ τ)
    (hmaps : ∀ v, 0 ≤ v → v ≤ 1 → ∀ t < T, ∀ s,
      LipschitzWith K (sourceFixedDitherMaps φ T v t s none) ∧
      |sourceFixedDitherMaps φ T v t s none 0| ≤ Z)
    (hβ : ∀ t < T, ∀ r s, |β t r s| ≤ B)
    (hβ' : ∀ t < T, ∀ r s, |β' t r s| ≤ B)
    (hβdiff : ∀ t < T, ∀ r s, |β t r s-β' t r s| ≤ ρ)

include hp hγ ha hga hL hB hZ hρ hε hε1 hδ hδ1 hτ hmaps hβ hβ' hβdiff

theorem sourceFilledDitherPath_localized_bound
    (G : (Fin p → D) → ℝ) (e0 : Θ) (z : D → Fin (T+1) → ℝ)
    (hstat : ‖sourceNormalizedVector (fun i =>
      ‖euclideanStaticCoordinates (C (σ i) ⊕ Fin (T+1))
        (joinDitherCovariates (e (σ i) e0 i,z i))‖)‖ ≤ E)
    (hgood : G ∈ labelTensorGood κ L) :
    let f0 := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0)
    let fd := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ)
    sourceHistoryError f0 fd T
      (sourceCorrectedPath f0 σ β (fun w => γ (κ w)) G (e0,z) T)
      (sourceCorrectedPath fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z) T) ≤
        sourceRegularizationError p (Fintype.card J) T a L B K E Z τ ε δ ρ := by
  let Lbig := (Fintype.card J : ℝ)*(a+Real.sqrt τ)*L
  let R := sourcePathRadius p Lbig B K E Z T
  have hLb : 0 ≤ Lbig := by dsimp [Lbig]; positivity
  have hGb := labelTensorGood_fill_bounds κ γ G hγ a ha hga L ε τ hε hε1 hτ hgood
  have hG0 : ‖orderedTensorForm (fun w => γ (κ w)*G w)‖ ≤
      Lbig*Real.sqrt (Fintype.card D : ℝ) := by
    apply hGb.1.trans
    dsimp [Lbig]
    gcongr
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hzero (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (t : ℕ) (ht : t < T) :
      ‖sourceNormalizedVector (fun i => sourceFixedDitherMaps φ T v t (σ i) none 0)‖ ≤ Z :=
    sourceNormalizedVector_uniform_bound _ Z hZ (fun i => (hmaps v hv hv1 t ht (σ i)).2)
  have hs0 := sourceCorrectedPath_radius_bound hp (sourceDitherStaticRows (Fin (T+1)) e) σ
    (sourceFixedDitherMaps φ T 0) β (fun w => γ (κ w)) G (e0,z) T K E Z Lbig B hLb hB
    (fun t ht s => (hmaps 0 le_rfl zero_le_one t ht s).1) (hzero 0 le_rfl zero_le_one)
    hstat hβ hG0 T le_rfl
  have hsd := sourceCorrectedPath_radius_bound hp (sourceDitherStaticRows (Fin (T+1)) e) σ
    (sourceFixedDitherMaps φ T δ) β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z)
    T K E Z Lbig B hLb hB (fun t ht s => (hmaps δ hδ hδ1 t ht s).1)
    (hzero δ hδ hδ1) hstat hβ' hGb.2.1 T le_rfl
  exact sourceFilledDitherPath_error_bound hp e σ φ T δ ε τ β β' κ γ G hγ a ha hga e0 z
    K R L B ρ E hL hB hρ hε hε1 hτ (fun t ht s => (hmaps 0 le_rfl zero_le_one t ht s).1)
    (fun k => (sourceDitherStaticNorm_column_bound e σ e0 z k).trans hstat)
    hβ hβdiff hgood hs0 hsd T le_rfl

omit L hL in
theorem sourceFilledDitherPath_error_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → (Fin p → D) → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → D))
    (e0 : Ω → Θ) (z : Ω → D → Fin (T+1) → ℝ) :
    let f0 := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0)
    let fd := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ)
    μ.real {ω | sourceRegularizationError p (Fintype.card J) T a (gaussianTensorThreshold p 1)
      B K E Z τ ε δ ρ < sourceHistoryError f0 fd T
        (sourceCorrectedPath f0 σ β (fun w => γ (κ w)) (G ω) (e0 ω,z ω) T)
        (sourceCorrectedPath fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w))
          (G ω) (e0 ω,z ω) T)} ≤
      μ.real {ω | E < ‖sourceNormalizedVector (fun i =>
        ‖euclideanStaticCoordinates (C (σ i) ⊕ Fin (T+1))
          (joinDitherCovariates (e (σ i) (e0 ω) i,z ω i))‖)‖}+
        (Fintype.card J : ℝ)*(2*Real.exp (-(Fintype.card D : ℝ))) := by
  dsimp only
  let A : Set Ω := {ω | E < ‖sourceNormalizedVector (fun i =>
    ‖euclideanStaticCoordinates (C (σ i) ⊕ Fin (T+1))
      (joinDitherCovariates (e (σ i) (e0 ω) i,z ω i))‖)‖}
  let N : Set Ω := G ⁻¹' (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ
  apply le_trans (measureReal_mono (μ := μ) (show _ ⊆ A ∪ N from ?_))
    ((measureReal_union_le A N).trans (add_le_add_left
      (gaussian_labelTensorGood_pullback_tail μ κ G hG hnoise) _))
  intro ω hbad
  by_contra hn
  have hs : ‖sourceNormalizedVector (fun i =>
      ‖euclideanStaticCoordinates (C (σ i) ⊕ Fin (T+1))
        (joinDitherCovariates (e (σ i) (e0 ω) i,z ω i))‖)‖ ≤ E := le_of_not_gt (not_or.mp hn).1
  have hg : G ω ∈ labelTensorGood κ (gaussianTensorThreshold p 1) := by
    simpa only [N, Set.mem_preimage, Set.mem_compl_iff, not_not] using (not_or.mp hn).2
  exact (not_lt_of_ge (sourceFilledDitherPath_localized_bound hp e σ φ T δ ε τ β β' κ γ
    hγ a ha hga K (gaussianTensorThreshold p 1) B E Z ρ
    (gaussianTensorThreshold_nonneg p 1 zero_le_one) hB hZ hρ hε hε1 hδ hδ1 hτ
    hmaps hβ hβ' hβdiff (G ω) (e0 ω) (z ω) hs hg)) hbad

end Coupling
end AmpLean
