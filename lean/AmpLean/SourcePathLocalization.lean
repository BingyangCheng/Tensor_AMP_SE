import AmpLean.SourcePathBounds
import AmpLean.GaussianLabelTensor

/-! Finite-path probability bounds for the actual corrected source. A single
Gaussian label event controls every step, even though all queries use the
same tensor. Static-array tightness is the only random input to the final
localization implication; connecting it to the initialization is separate. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem sourceCorrectedPath_tail
    {Ω Θ D S J : Type} {C : S → Type*} [MeasurableSpace Ω]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype J] [DecidableEq J]
    [∀ s, Fintype (C s)] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hp : 0 < p) (erow : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ j, |γ j| ≤ a)
    (e : Ω → Θ) (G : Ω → (Fin p → D) → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → D))
    (T : ℕ) (K : ℝ≥0) (E Z B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ t < T, ∀ s, LipschitzWith K (φ t s none))
    (hzero : ∀ t < T, ‖sourceNormalizedVector (fun i => φ t (σ i) none 0)‖ ≤ Z)
    (hβ : ∀ t < T, ∀ r s, |β t r s| ≤ B) :
    let L := (Fintype.card J : ℝ)*a*gaussianTensorThreshold p 1
    let f := sourceRowQueries erow σ φ
    μ.real {ω | ∃ t ≤ T, sourcePathRadius p L B K E Z t <
      sourceHistorySize f t (sourceCorrectedPath f σ β (fun w => γ (κ w)) (G ω) (e ω) t)} ≤
      μ.real {ω | E < ‖sourceNormalizedVector (fun i =>
        ‖(WithLp.equiv 2 (C (σ i) → ℝ)).symm (erow (σ i) (e ω) i)‖)‖} +
        (Fintype.card J : ℝ)*(2*Real.exp (-(Fintype.card D : ℝ))) := by
  dsimp only
  let L := (Fintype.card J : ℝ)*a*gaussianTensorThreshold p 1
  let A : Set Ω := {ω | E < ‖sourceNormalizedVector (fun i =>
    ‖(WithLp.equiv 2 (C (σ i) → ℝ)).symm (erow (σ i) (e ω) i)‖)‖}
  let N : Set Ω := G ⁻¹' (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ
  have hsub : {ω | ∃ t ≤ T, sourcePathRadius p L B K E Z t <
      sourceHistorySize (sourceRowQueries erow σ φ) t
        (sourceCorrectedPath (sourceRowQueries erow σ φ) σ β (fun w => γ (κ w)) (G ω) (e ω) t)} ⊆ A ∪ N := by
    rintro ω ⟨t,ht,hbad⟩
    by_contra hn
    have he : ‖sourceNormalizedVector (fun i =>
        ‖(WithLp.equiv 2 (C (σ i) → ℝ)).symm (erow (σ i) (e ω) i)‖)‖ ≤ E := by
      have h := (not_or.mp hn).1
      exact le_of_not_gt h
    have hg : G ω ∈ labelTensorGood κ (gaussianTensorThreshold p 1) := by
      have h := (not_or.mp hn).2
      simpa only [N, Set.mem_preimage, Set.mem_compl_iff, not_not] using h
    have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha)
      (gaussianTensorThreshold_nonneg p 1 zero_le_one)
    have hb := sourceCorrectedPath_radius_bound hp erow σ φ β (fun w => γ (κ w))
      (G ω) (e ω) T K E Z L B hL hB hφ hzero he hβ
      (orderedTensorForm_label_bound κ γ (G ω) (gaussianTensorThreshold p 1) a ha hγ hg) t ht
    exact (not_lt_of_ge hb) hbad
  calc
    _ ≤ μ.real (A ∪ N) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real N := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left (gaussian_labelTensorGood_pullback_tail μ κ G hG hnoise) _

/-- Static-row tightness propagates through the actual fixed-horizon source
recursion, without prior query bounds or any query-Gram lower bound. -/
theorem sourceCorrectedPath_tight
    {Ω Θ D : ℕ → Type} {S J : Type} {C : S → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (D n)] [Fintype J] [DecidableEq J] [∀ s, Fintype (C s)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (hp : 0 < p) (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (σ : (n : ℕ) → D n → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (n : ℕ) → (Fin p → D n) → J) (γ : J → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ j, |γ j| ≤ a)
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (T : ℕ) (K : ℝ≥0) (Z B : ℝ) (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (hφ : ∀ t < T, ∀ s, LipschitzWith K (φ t s none))
    (hzero : ∀ n t, t < T → ‖sourceNormalizedVector (fun i => φ t (σ n i) none 0)‖ ≤ Z)
    (hβ : ∀ t < T, ∀ r s, |β t r s| ≤ B)
    (hstatic : ∀ η > 0, ∃ E ≥ 0, ∀ᶠ n in atTop,
      (μ n).real {ω | E < ‖sourceNormalizedVector (fun i =>
        ‖(WithLp.equiv 2 (C (σ n i) → ℝ)).symm (erow n (σ n i) (e n ω) i)‖)‖} ≤ η) :
    ∀ η > 0, ∃ R ≥ 0, ∀ᶠ n in atTop,
      (μ n).real {ω | R < sourceHistorySize (sourceRowQueries (erow n) (σ n) φ) T
        (sourceCorrectedPath (sourceRowQueries (erow n) (σ n) φ) (σ n) β
          (fun w => γ (κ n w)) (G n ω) (e n ω) T)} ≤ η := by
  intro η hη
  obtain ⟨E,hE,hstat⟩ := hstatic (η/2) (by positivity)
  let L := (Fintype.card J : ℝ)*a*gaussianTensorThreshold p 1
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha)
    (gaussianTensorThreshold_nonneg p 1 zero_le_one)
  refine ⟨sourcePathRadius p L B K E Z T,
    sourcePathRadius_nonneg p L B K E Z hL hB K.coe_nonneg hE hZ T, ?_⟩
  have htail : Tendsto (fun n => (Fintype.card J : ℝ)*
      (2*Real.exp (-(Fintype.card (D n) : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2).const_mul (Fintype.card J : ℝ)
  have hsmall := htail.eventually (gt_mem_nhds (show (0 : ℝ) < η/2 by positivity))
  filter_upwards [hstat,hsmall] with n hn hsmalln
  have ht := sourceCorrectedPath_tail (μ n) hp (erow n) (σ n) φ β (κ n) γ a ha hγ
    (e n) (G n) (hG n) (hnoise n) T K E Z B hB hφ (hzero n) hβ
  have hsub : {ω | sourcePathRadius p L B K E Z T <
      sourceHistorySize (sourceRowQueries (erow n) (σ n) φ) T
        (sourceCorrectedPath (sourceRowQueries (erow n) (σ n) φ) (σ n) β
          (fun w => γ (κ n w)) (G n ω) (e n ω) T)} ⊆
      {ω | ∃ t ≤ T, sourcePathRadius p L B K E Z t <
        sourceHistorySize (sourceRowQueries (erow n) (σ n) φ) t
          (sourceCorrectedPath (sourceRowQueries (erow n) (σ n) φ) (σ n) β
            (fun w => γ (κ n w)) (G n ω) (e n ω) t)} := by
    intro ω hω
    exact ⟨T,le_rfl,hω⟩
  have hh := (measureReal_mono (μ := μ n) hsub).trans ht
  linarith

end AmpLean
