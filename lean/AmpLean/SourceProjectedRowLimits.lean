import AmpLean.SourceProjectedRows
import AmpLean.SourceFilledDitherPath

/-! Specieswise PL(2) approximations for the actual source paths, and the
nested L2 comparison needed to remove both regularizations. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2400000

section Rows
variable {Ω Θ D : ℕ → Type} {S : Type} {C : S → Type*} {p : ℕ}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ) (T : ℕ)

omit [∀ n, Nonempty (D n)] [∀ n, IsProbabilityMeasure (μ n)]
  [∀ n s, Nonempty {i : D n // σ n i = s}] in
theorem sourceFilledDitherPL2History_projected (ε δ τ : ℝ)
    (h : SourceDitherPL2History μ σ erow e G η
      (sameDegreeFillAmplitudes γ ε τ) lam φ dφ T δ) (s : S) :
    PseudoLipschitzTwoRowLimit
      (fun n => (μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))))
      (fun n z (i : {i : D n // σ n i = s}) =>
        sourceProjectedDitherPathRow (erow n) (σ n) φ
          (sourceRegularizedReactionTable η γ lam φ dφ T ε δ τ)
          (fun w => sameDegreeFillAmplitudes γ ε τ (σ n ∘ w)) (G n z.1) T (e n z.1) z.2 δ s i)
      (euclideanGaussianRowLaw (η s)
        (sourceDitherPopulationFactor η (sameDegreeFillAmplitudes γ ε τ) lam φ
          (sourceDitherTime T) δ T s)) := by
  let φd := sourceFixedDitherMaps φ T δ
  let erowd := fun n => sourceDitherStaticRows (Fin (T+1)) (erow n)
  let β := sourceRegularizedReactionTable η γ lam φ dφ T ε δ τ
  let H := fun n => gaussianObservedHistory
    (sourceCausalQueries (sourceCausalReactionQueries (sourceRowQueries (erowd n) (σ n) φd) (σ n) β)
      (fun w => sameDegreeFillAmplitudes γ ε τ (σ n ∘ w)))
    (fun z : Ω n × (D n → Fin (T+1) → ℝ) => (e n z.1,z.2)) (fun z => G n z.1) T
  let rows := fun n z (i : {i : D n // σ n i = s}) =>
    sourceCorrectedHistoryRow (erowd n) (σ n) φd β s T (H n z) i
  let law := euclideanGaussianRowLaw
    (gaussianDitherCovariateLaw (J := Fin (T+1)) (η s))
    (sourceDitherPopulationFactor η (sameDegreeFillAmplitudes γ ε τ) lam φ
      (sourceDitherTime T) δ T s)
  have hrow : PseudoLipschitzTwoRowLimit
      (fun n => (μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))))
      rows law := h s
  have hproj := pseudoLipschitzTwoRowLimit_continuousLinearMap _ rows law hrow
    (euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit T))
  have hlaw := (euclideanGaussianRow_dither_forget (K := Fin (T+1)) (η s)
    (sourceDitherPopulationFactor η (sameDegreeFillAmplitudes γ ε τ) lam φ
      (sourceDitherTime T) δ T s)).map_eq
  change law.map (euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit T)) = _ at hlaw
  rw [hlaw] at hproj
  convert hproj using 1
  funext n z i
  unfold sourceProjectedDitherPathRow rows sourceCorrectedHistoryRow
  rw [sourceCorrectedPath_eq_observed_sample
    (sourceRowQueries (erowd n) (σ n) φd) (σ n) β _
    (fun z : Ω n × (D n → Fin (T+1) → ℝ) => (e n z.1,z.2)) (fun z => G n z.1) T z]

theorem sourcePopulationRows_nested_l2
    (herow : ∀ n s i, Measurable (fun θ => erow n s θ i))
    (he : ∀ n, Measurable (e n)) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hη : ∀ s, Integrable (fun x : C s → ℝ => ∑ c, (x c)^2) (η s))
    (hγ : ∀ j, 0 ≤ γ j) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0)
    (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → ℝ≥0)
    (hd : ∀ t < T, ∀ s l r, LipschitzWith (B t s l r) (fun x => dφ t s l x (Pi.single r 1)))
    (hp : 0 < p) (ε δ : ℕ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hε0 : ∀ k, 0 ≤ ε k) (hδ0 : ∀ k, 0 ≤ δ k)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (s : S) :
    NestedProbabilitySmall
      (fun n => (μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))))
      (fun k n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        ‖sourcePathRow (erow n) (σ n) φ (sourcePopulationReactionTable η γ lam φ dφ)
          (fun w => γ (σ n ∘ w)) (G n z.1) (e n z.1) T s i -
          sourceProjectedDitherPathRow (erow n) (σ n) φ
            (sourceRegularizedReactionTable η γ lam φ dφ T (ε k) (δ k) τ)
            (fun w => sameDegreeFillAmplitudes γ (ε k) τ (σ n ∘ w))
            (G n z.1) T (e n z.1) z.2 (δ k) s i‖^2)) := by
  letI : ∀ n, IsProbabilityMeasure (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))) :=
    fun n => ⟨by simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩
  have hpath := sourcePopulationPathCoupling_nested η hη γ hγ lam (fun s => (hlam s).le)
    φ dφ T A hφ B hd ε δ τ hδ0 hε hδ μ σ erow herow e G he hG hnoise
    hlam hprop hdim hinit hp hτ hε0
  have hratio : Tendsto
      (fun n => (Fintype.card (D n) : ℝ)/Fintype.card {i : D n // σ n i = s})
      atTop (𝓝 (lam s)⁻¹) :=
    subarray_inverse_proportion_limit (lam s) (hlam s)
      (by simpa only [sourceSpeciesProportion_eq_card] using hprop s)
  apply NestedProbabilitySmall.of_eventual_square_bound _ _ _ hpath
    (fun k n z => sourceDitherPathError_nonneg (erow n) (σ n) φ T _ _ _ _ _ _ _ _ _ _)
    ((lam s)⁻¹+1) (by have hs := hlam s; positivity)
  filter_upwards [hratio.eventually (gt_mem_nhds
    (show (lam s)⁻¹ < (lam s)⁻¹+1 by linarith))] with n hn
  intro k z
  exact (sourceDitherPathRow_error_bound (erow n) (σ n) φ T _ _ _ _ _ _ _ _ _ _ s).trans
    (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))

end Rows
end AmpLean
