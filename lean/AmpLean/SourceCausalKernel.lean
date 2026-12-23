import AmpLean.SourceCausalReactions
import AmpLean.SourceCausalFieldLaw

/-! The triangular reaction identities identify the causal field with
the normalized kernel used in the PL(2) transfer. `SourceCausalPopulation`
identifies the population coefficients, and `SourceCausalGaussianHistory`
iterates the row-law step. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 1600000

section KernelIdentification
variable {Θ I S : Type} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
variable (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (σ : I → S)

omit [MeasurableSpace Θ] in
/-- Reindexing and linearity identify the regression mean at its original
finite-system scale. No inverse or covariance limit is assumed here. -/
theorem source_causal_corrected_mean {p : ℕ} (γ : (Fin p → S) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t)
    (W : Matrix I (GaussianStackIndex Unit t) ℝ)
    (b : Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → S → ℝ)
    (c : I → ℝ) :
    let q := fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r
    let w := fun ri : GaussianStackIndex Unit t × I => normalizedQueryMatrix W ri.2 ri.1
    (∀ ri, normalizedQueryMatrix (sourceCausalRawRows t θ) ri.2 ri.1 =
      w ri + sourceReactionVector σ q b (some ri.1) ri.2) →
    (∀ i, (Real.sqrt (Fintype.card I : ℝ))⁻¹ * c i = sourceReactionVector σ q b none i) →
    sourceCorrectedMean σ q γ w b = fun i => (Real.sqrt (Fintype.card I : ℝ))⁻¹ *
      ((sourceCausalQueries f (fun u => γ (σ ∘ u)) t θ).mulVec
        ((gaussianRegression (gaussianHistoryStack
          (sourceCausalQueries f (fun u => γ (σ ∘ u))) t θ)).mulVec
          (gaussianHistoryResponses t θ)) i - c i) := by
  dsimp only
  intro hOld hNew
  rw [source_causal_new_response, source_causal_fitted_response,
    ← sourceCorrectedMean_gaussianRegression]
  have hy :
      ((fun ri : GaussianStackIndex Unit t × I => normalizedQueryMatrix W ri.2 ri.1) +
        fun ri => sourceReactionVector σ
          (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r)
          b (some ri.1) ri.2) =
      (Real.sqrt (Fintype.card I : ℝ))⁻¹ •
        (fun ri => sourceCausalRawRows t θ ri.2 ri.1) := by
    funext ri
    exact (hOld ri).symm
  rw [hy, Matrix.mulVec_smul, Matrix.mulVec_smul]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hNew i]
  ring

/-- The full conditional field law, rather than just its covariance, agrees
with the canonical normalized source kernel on the original Gram event. -/
theorem source_causal_kernel_eq_normalized [Nonempty I]
    (hf : ∀ t, Measurable (f t)) {p : ℕ} (hp : 3 ≤ p)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (t : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (c : GaussianHistory Θ I t → I → ℝ) (hc : Measurable c)
    (W : GaussianHistory Θ I t → Matrix I (GaussianStackIndex Unit t) ℝ)
    (B : Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → S → ℝ)
    (hq : Measurable (fun θ r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r))
    (hm : Measurable (fun θ => sourceCorrectedMean σ
      (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r) γ
      (fun ri => normalizedQueryMatrix (W θ) ri.2 ri.1) B))
    (θ : GaussianHistory Θ I t)
    (hθ : θ ∈ sourceQueryGramEvent (sourceCausalQueryMatrix f t) a b)
    (hOld : ∀ ri : GaussianStackIndex Unit t × I,
      normalizedQueryMatrix (sourceCausalRawRows t θ) ri.2 ri.1 =
      normalizedQueryMatrix (W θ) ri.2 ri.1 +
        sourceReactionVector σ
          (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r)
          B (some ri.1) ri.2)
    (hNew : ∀ i, (Real.sqrt (Fintype.card I : ℝ))⁻¹ * c θ i =
      sourceReactionVector σ
        (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r) B none i) :
    sourceCausalNormalizedFieldKernel f hf (fun u => γ (σ ∘ u)) t c hc θ =
      sourceNormalizedFieldKernel σ
        (fun θ r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r) hq γ
        (fun θ => sourceCorrectedMean σ
          (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r) γ
          (fun ri => normalizedQueryMatrix (W θ) ri.2 ri.1) B) hm θ := by
  have hE : θ ∈ sourceQueryGramEvent (sourceEnlargedQueries f t) a b := by
    rwa [source_causal_gram_event] at hθ
  have hmean := source_causal_corrected_mean f σ γ t θ (W θ) B (c θ) hOld hNew
  have hAffine : Measurable (normalizedAffineSample (sourceCorrectedMean σ
      (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r) γ
      (fun ri => normalizedQueryMatrix (W θ) ri.2 ri.1) B)) :=
    measurable_normalizedAffineSample (fun _ => _) id measurable_const measurable_id
  rw [sourceCausalNormalizedFieldKernel_eq_stacked f hf hp (fun u => γ (σ ∘ u))
    γmin γmax hmin (fun u => hγ _) t a b ha hab c hc θ hE]
  rw [sourceNormalizedFieldKernel, historyMapKernel_apply, sourceProjectedNoiseKernel_apply,
    Measure.map_map hAffine (measurable_matrix_mulVec _)]
  congr 1
  funext g i
  simp only [Function.comp_apply, normalizedAffineSample]
  rw [congrFun hmean i, source_causal_new_response, source_causal_residual]
  ring

/-- The target-path local kernel premise is derived for a causal sequence of
deterministic reactions. W is the genuine corrected old history, and the new
field is generated by the same Gaussian tensor. No posterior or stack
identification is supplied as an additional assumption. -/
theorem source_causal_reaction_local_kernel {Ω : Type*}
    [MeasurableSpace Ω] [Nonempty I]
    (hf : ∀ t, Measurable (f t))
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    {p : ℕ} (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ)
    (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → (Fin p → I) → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → I)) (hind : IndepFun e G μ)
    (t : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let c := sourceCausalReaction f σ β
    let fr := sourceCausalReactionQueries f σ β
    let H := fun t => gaussianObservedHistory (sourceCausalQueries fr (fun u => γ (σ ∘ u))) e G t
    let F := sourceCausalQueryMatrix fr t
    let q := fun θ r i => normalizedQueryMatrix (F θ) i r
    let w := fun θ (ri : GaussianStackIndex Unit t × I) =>
      normalizedQueryMatrix (sourceCausalCorrectedRows f σ β t θ) ri.2 ri.1
    let m := fun θ => sourceCorrectedMean σ (q θ) γ (w θ) (sourceCausalReactionCoefficients β t)
    ∃ hq : Measurable q, ∃ hm : Measurable m,
      (μ.restrict (H t ⁻¹' sourceQueryGramEvent F a b)).map
        (fun ω => (H t ω, fun i => (Real.sqrt (Fintype.card I : ℝ))⁻¹ *
          (rawToCorrected c (t + 1) (H (t + 1) ω)).2 i)) =
      ((μ.map (H t)).restrict (sourceQueryGramEvent F a b)) ⊗ₘ
        sourceNormalizedFieldKernel σ q hq γ m hm := by
  dsimp only
  let c := sourceCausalReaction f σ β
  let fr := sourceCausalReactionQueries f σ β
  have hc : ∀ t, Measurable (c t) := measurable_sourceCausalReaction f σ β hf
  have hfr : ∀ t, Measurable (fr t) := measurable_sourceCausalReactionQueries f σ β hf
  let q := fun θ r i => normalizedQueryMatrix (sourceCausalQueryMatrix fr t θ) i r
  let w := fun θ (ri : GaussianStackIndex Unit t × I) =>
    normalizedQueryMatrix (sourceCausalCorrectedRows f σ β t θ) ri.2 ri.1
  have hq : Measurable q := measurable_normalizedHistoryQueries _
    (measurable_sourceCausalQueryMatrix fr hfr t)
  have hw : Measurable w := by
    have h := measurable_normalizedHistoryQueries _
      (measurable_sourceCausalCorrectedRows f σ β hf t)
    exact measurable_pi_lambda _ (fun ri => (measurable_pi_apply ri.2).comp
      ((measurable_pi_apply ri.1).comp h))
  have hm := measurable_sourceCorrectedMean σ q hq γ w hw (sourceCausalReactionCoefficients β t)
  refine ⟨hq, hm, ?_⟩
  have hj := source_corrected_current_gram_field_law f hf c hc hp
    (fun u => γ (σ ∘ u)) γmin γmax hmin (fun u => hγ _)
    μ e G he hG hnoise hind t a b ha hab
  change (μ.restrict (_ ⁻¹' sourceQueryGramEvent (sourceEnlargedQueries fr t) a b)).map _ =
    ((μ.map _).restrict (sourceQueryGramEvent (sourceEnlargedQueries fr t) a b)) ⊗ₘ _ at hj
  rw [← source_causal_gram_event fr t a b] at hj
  refine hj.trans ?_
  apply Measure.compProd_congr
  filter_upwards [ae_restrict_mem
    (measurableSet_sourceQueryGramEvent _ (measurable_sourceCausalQueryMatrix fr hfr t) a b)]
    with θ hθ
  exact source_causal_kernel_eq_normalized fr σ hfr hp γ γmin γmax hmin hγ t a b ha hab
    (fun θ => c t (rawToCorrected c t θ)) ((hc t).comp (measurable_rawToCorrected c hc t))
    (sourceCausalCorrectedRows f σ β t) (sourceCausalReactionCoefficients β t) hq hm θ hθ
    (source_causal_old_reaction_normalized f σ β t θ)
    (source_causal_new_reaction_normalized f σ β t θ)

end KernelIdentification
end AmpLean
