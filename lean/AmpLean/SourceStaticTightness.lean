import AmpLean.SourcePathLocalization
import AmpLean.SourceQueryMoments
import AmpLean.GaussianDitherInitialization

/-! The static norm needed for source-path localization follows from the
original specieswise W2 initialization. The same conclusion holds after
adjoining the finite Gaussian dither block on the product extension. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem probabilityLimit_norm_tight {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [SeminormedAddCommGroup E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (x : E) (hX : ProbabilityLimit μ X x) :
    ∀ η > 0, ∃ R ≥ 0, ∀ᶠ n in atTop,
      (μ n).real {ω | R < ‖X n ω‖} ≤ η := by
  intro η hη
  refine ⟨‖x‖+1, by positivity, ?_⟩
  have ht := (hX 1 zero_lt_one).eventually (gt_mem_nhds hη)
  filter_upwards [ht] with n hn
  apply le_trans (measureReal_mono (μ := μ n) (show
    {ω | ‖x‖+1 < ‖X n ω‖} ⊆ {ω | 1 ≤ dist (X n ω) x} from by
      intro ω hω
      change ‖x‖+1 < ‖X n ω‖ at hω
      change 1 ≤ dist (X n ω) x
      rw [dist_eq_norm]
      have hb := norm_le_norm_add_norm_sub' (X n ω) x
      linarith)) hn.le

theorem sourceStaticEnergy_species_limit
    {Ω D : ℕ → Type*} {S : Type*} {C : S → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (n : ℕ) → Ω n → (s : S) → D n → C s → ℝ)
    (ν : (s : S) → Measure (EuclideanSpace ℝ (C s)))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) => euclideanStaticCoordinates (C s) (H n ω s i)) (ν s))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ProbabilityLimit μ (fun n ω =>
      ‖sourceNormalizedVector (fun i => ‖euclideanStaticCoordinates (C (σ n i)) (H n ω (σ n i) i)‖)‖^2)
      (∑ s, lam s * ∫ x, ‖x‖^2 ∂ν s) := by
  let F := fun n ω (i : D n) (_ : Unit) =>
    ‖euclideanStaticCoordinates (C (σ n i)) (H n ω (σ n i) i)‖
  have hF (s : S) (n : ℕ) (ω : Ω n) (i : {i : D n // σ n i = s}) (u : Unit) :
      F n ω i u = ‖euclideanStaticCoordinates (C s) (H n ω s i)‖ := by
    dsimp [F]
    exact congrArg (fun s => ‖euclideanStaticCoordinates (C s) (H n ω s i)‖) i.property
  have h := source_query_gram_limit_of_pl2 μ σ _ ν hrow
    (fun s (_ : Unit) (x : EuclideanSpace ℝ (C s)) => ‖x‖) (fun _ _ => 1)
    (fun _ _ => lipschitzWith_one_norm) F hF lam hprop
  have he := probabilityLimit_continuousAt μ _ _ h
    (fun M : Unit → Unit → ℝ => M () ())
    ((continuous_apply ()).comp (continuous_apply ())).continuousAt
  convert he using 1
  · funext n ω
    rw [sourceNormalizedVector_norm_sq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, F, pow_two]
  · simp only [pow_two]

theorem sourceStaticNorm_species_tight
    {Ω D : ℕ → Type*} {S : Type*} {C : S → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (n : ℕ) → Ω n → (s : S) → D n → C s → ℝ)
    (ν : (s : S) → Measure (EuclideanSpace ℝ (C s)))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) => euclideanStaticCoordinates (C s) (H n ω s i)) (ν s))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ∀ η > 0, ∃ E ≥ 0, ∀ᶠ n in atTop,
      (μ n).real {ω | E < ‖sourceNormalizedVector (fun i =>
        ‖euclideanStaticCoordinates (C (σ n i)) (H n ω (σ n i) i)‖)‖} ≤ η := by
  have h := sourceStaticEnergy_species_limit μ σ H ν hrow lam hprop
  have hs := probabilityLimit_continuousAt μ _ _ h Real.sqrt Real.continuous_sqrt.continuousAt
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    probabilityLimit_norm_tight μ _ _ hs

theorem sourceStaticNorm_wasserstein_tight
    {Ω D : ℕ → Type*} {S : Type*} {C : S → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (n : ℕ) → Ω n → (s : S) → D n → C s → ℝ)
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun x : C s → ℝ => ∑ c, (x c)^2) (η s))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (H n ω s i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0) :
    ∀ q > 0, ∃ E ≥ 0, ∀ᶠ n in atTop,
      (μ n).real {ω | E < ‖sourceNormalizedVector (fun i =>
        ‖euclideanStaticCoordinates (C (σ n i)) (H n ω (σ n i) i)‖)‖} ≤ q := by
  exact sourceStaticNorm_species_tight μ σ H _
    (fun s => empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit μ _
      (euclideanStaticSecondMomentLaw (η s) (hη s)) (hinit s)) lam hprop

theorem sourceDitherStaticNorm_wasserstein_tight
    {Ω D : ℕ → Type*} {S K : Type*} {C : S → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (D n)]
    [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (n : ℕ) → Ω n → (s : S) → D n → C s → ℝ)
    (hH : ∀ n s i, Measurable (fun ω => H n ω s i))
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun x : C s → ℝ => ∑ c, (x c)^2) (η s))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (H n ω s i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0) :
    ∀ q > 0, ∃ E ≥ 0, ∀ᶠ n in atTop,
      ((μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector K))).real
        {z | E < ‖sourceNormalizedVector (fun i =>
          ‖euclideanStaticCoordinates (C (σ n i) ⊕ K)
            (joinDitherCovariates (H n z.1 (σ n i) i,z.2 i))‖)‖} ≤ q := by
  letI : ∀ n, IsProbabilityMeasure (Measure.pi (fun _ : D n => standardGaussianVector K)) :=
    fun n => ⟨by simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩
  have hrow (s : S) := gaussianDither_static_pl2_limit (K := K) μ
    (fun n (i : {i : D n // σ n i = s}) => i.val) (fun _ => Subtype.val_injective)
    (fun n ω (i : {i : D n // σ n i = s}) => H n ω s i)
    (fun n i => hH n s i) (η s) (hη s)
    (empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit μ _
      (euclideanStaticSecondMomentLaw (η s) (hη s)) (hinit s))
    (subarray_card_tendsto_atTop (lam s) (hlam s)
      (by simpa only [sourceSpeciesProportion_eq_card] using hprop s) hdim)
  exact sourceStaticNorm_species_tight
    (fun n => (μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector K))) σ
    (fun n z s i => joinDitherCovariates (H n z.1 s i,z.2 i))
    (fun s => (gaussianDitherCovariateLaw (J := K) (η s)).map (euclideanStaticCoordinates (C s ⊕ K)))
    hrow lam hprop

end AmpLean
