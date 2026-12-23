import AmpLean.SourceProjectedRowLimits

/-! Removing the Gaussian fill and query dither gives the corrected-history
PL(2) limit for sparse interactions, including singular population covariances.
The hypotheses cover initialization, independence, species proportions,
a fixed horizon and row-map regularity. After taking the dimension limit at
fixed regularization, the proof sends both perturbations to zero along
r k = 1/(k+1). `SourceProjectedRowLimits` controls the path error for any
two nonnegative sequences tending to zero. `SourceEmpiricalWasserstein`
gives the empirical W₂ limit, and `NativeAMPMainTheorem` transfers the
result to AMP with empirical coefficients. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 3000000

section Source
variable {Ω Θ D : ℕ → Type} {S : Type} {C : S → Type*} {p : ℕ}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [Nonempty S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (herow : ∀ n s i, Measurable (fun θ => erow n s θ i))
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (he : ∀ n, Measurable (e n)) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hind : ∀ n, IndepFun (e n) (G n) (μ n))
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun x : C s → ℝ => ∑ c, (x c)^2) (η s))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (hφm : ∀ t s l, Measurable (φ t s l))
    (hprefix : ∀ t s l x,
      φ (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x))
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ)
    (hdm : ∀ t s l, Measurable (dφ t s l))
    (hd : ∀ t s l x w, HasFDerivAt
      (fun v => φ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (x,v)))
      (dφ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (x,w))) w)
    (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (T : ℕ) (A B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (hb : ∀ t < T, ∀ s l x, ‖dφ t s l x‖₊ ≤ B t s l)
    (B' : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → ℝ≥0)
    (hdlip : ∀ t < T, ∀ s l r, LipschitzWith (B' t s l r) (fun x => dφ t s l x (Pi.single r 1)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0)

include herow he hG hnoise hind hη hlam hprop hφm hprefix hdm hd hp hγ hφ hb hdlip hdim hinit

theorem source_degenerate_path_pl2_history (s : S) :
    PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourcePathRow (erow n) (σ n) φ (sourcePopulationReactionTable η γ lam φ dφ)
          (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T s i)
      (euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ T s)) := by
  let r : ℕ → ℝ := fun k => ((k : ℝ)+1)⁻¹
  have hrpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  letI : ∀ n, Nonempty (D n) := fun n =>
    ⟨(Classical.choice (inferInstance : Nonempty {i : D n // σ n i = Classical.choice
      (inferInstance : Nonempty S)})).val⟩
  letI : ∀ n, IsProbabilityMeasure (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))) :=
    fun n => ⟨by simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩
  let P := fun n => (μ n).prod
    (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1))))
  let X := fun n ω (i : {i : D n // σ n i = s}) =>
    sourcePathRow (erow n) (σ n) φ (sourcePopulationReactionTable η γ lam φ dφ)
      (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T s i
  let Y := fun k n (z : Ω n × (D n → Fin (T+1) → ℝ)) (i : {i : D n // σ n i = s}) =>
    sourceProjectedDitherPathRow (erow n) (σ n) φ
      (sourceRegularizedReactionTable η γ lam φ dφ T (r k) (r k) 1)
      (fun w => sameDegreeFillAmplitudes γ (r k) 1 (σ n ∘ w)) (G n z.1) T (e n z.1) z.2 (r k) s i
  let ρ := fun k => gaussianHistorySecondMomentLaw (η s)
    (sourceDitherPopulationFactor η (sameDegreeFillAmplitudes γ (r k) 1) lam φ
      (sourceDitherTime T) (r k) T s) (hη s)
  let ν := gaussianHistorySecondMomentLaw (η s) (sourcePopulationFactor η γ lam φ T s) (hη s)
  have hY (k : ℕ) : PseudoLipschitzTwoRowLimit P (Y k) (ρ k).measure := by
    have hfixed := source_filled_dither_gaussian_pl2_history μ σ erow herow e G he hG hnoise
      hind η hη lam hlam hprop φ hφm hprefix dφ hdm hd hp γ (r k) 1 (hrpos k) zero_lt_one
      T (r k) (hrpos k) A B hφ hb hdim hinit
    exact sourceFilledDitherPL2History_projected μ σ erow e G η γ lam φ dφ T
      (r k) (r k) 1 hfixed s
  have herr : NestedProbabilitySmall P (fun k n z =>
      finiteRowAverage (fun i => ‖X n z.1 i-Y k n z i‖^2)) :=
    sourcePopulationRows_nested_l2 μ σ erow e G η γ lam φ dφ T herow he hG hnoise hη hγ
      hlam hprop hdim hinit A hφ B' hdlip (by omega) r r 1 zero_le_one
      (fun k => (hrpos k).le) (fun k => (hrpos k).le) hr hr s
  have hpop : Tendsto (fun k => wassersteinTwo (ρ k) ν) atTop (𝓝 0) :=
    sourceFilledDitherPopulationLaw_tendsto_zero η hη γ lam φ A hγ r r hr hr
      (fun k => (hrpos k).le) 1 (fun s => (hlam s).le) T hφ s
  have hresult := pseudoLipschitzTwoRowLimit_of_nested_wasserstein P
    (fun n z i => X n z.1 i) Y ρ ν herr hY hpop
  exact (pseudoLipschitzTwoRowLimit_product_fst_iff μ
    (fun n => Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))) X ν.measure).mp hresult

theorem source_degenerate_gaussian_pl2_history :
    let β := sourcePopulationReactionTable η γ lam φ dφ
    let H := fun n => gaussianObservedHistory
      (sourceCausalQueries (sourceCausalReactionQueries (sourceRowQueries (erow n) (σ n) φ)
        (σ n) β) (fun w => γ (σ n ∘ w))) (e n) (G n) T
    ∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourceCorrectedHistoryRow (erow n) (σ n) φ β s T (H n ω) i)
      (euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ T s)) := by
  dsimp only
  intro s
  have h := source_degenerate_path_pl2_history μ σ erow herow e G he hG hnoise hind η hη
    lam hlam hprop φ hφm hprefix dφ hdm hd hp γ hγ T A B hφ hb B' hdlip hdim hinit s
  simpa only [sourcePathRow, sourceCorrectedPath_eq_observed_sample,
    sourceCorrectedHistoryRow] using h

end Source
end AmpLean
