import AmpLean.SourceCurrentEvent
import AmpLean.CausalCorrections

/-! Exact next-field laws for a causal source driven by one Gaussian tensor.
The field is normalized by sqrt(d) after a measurable history correction.
The posterior is derived on the original current query-Gram event and has a
stacked regression representation there. Identification of a particular AMP
reaction and the canonical source row-update kernel is a separate step. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000

section CausalField
variable {Θ I : Type} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
variable (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (hf : ∀ t, Measurable (f t))

noncomputable def sourceCausalNormalizedField {p : ℕ} (γ : (Fin p → I) → ℝ)
    (T : ℕ) (c : GaussianHistory Θ I T → I → ℝ)
    (z : GaussianHistory Θ I T × ((Fin p → I) → ℝ)) : I → ℝ :=
  fun i => (Real.sqrt (Fintype.card I : ℝ))⁻¹ *
    ((sourceCausalQueries f γ T z.1).mulVec z.2 i - c z.1 i)

include hf in
theorem measurable_sourceCausalNormalizedField {p : ℕ} (γ : (Fin p → I) → ℝ)
    (T : ℕ) (c : GaussianHistory Θ I T → I → ℝ) (hc : Measurable c) :
    Measurable (sourceCausalNormalizedField f γ T c) := by
  have h := (measurable_historyLinearObservation (sourceCausalQueries f γ T)
    (measurable_sourceCausalQueries f hf γ T)).sub (hc.comp measurable_fst)
  exact measurable_pi_lambda _ (fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp h))

noncomputable def sourceCausalNormalizedFieldKernel {p : ℕ} (γ : (Fin p → I) → ℝ)
    (T : ℕ) (c : GaussianHistory Θ I T → I → ℝ) (hc : Measurable c) :
    Kernel (GaussianHistory Θ I T) (I → ℝ) :=
  historyMapKernel
    (gaussianHistoryBelief (sourceCausalQueries f γ) (measurable_sourceCausalQueries f hf γ) T).kernel
    (sourceCausalNormalizedField f γ T c) (measurable_sourceCausalNormalizedField f hf γ T c hc)

instance {p : ℕ} (γ : (Fin p → I) → ℝ) (T : ℕ)
    (c : GaussianHistory Θ I T → I → ℝ) (hc : Measurable c) :
    IsMarkovKernel (sourceCausalNormalizedFieldKernel f hf γ T c hc) := by
  unfold sourceCausalNormalizedFieldKernel
  infer_instance

/-- The normalized corrected next field and its full past have the indicated
joint kernel under the original probability space restricted to the current
Gram event. No posterior invariant is assumed as an additional premise. -/
theorem source_current_gram_field_joint_law {Ω : Type*} [MeasurableSpace Ω] [Nonempty I]
    {p : ℕ} (hp : 3 ≤ p) (γ : (Fin p → I) → ℝ)
    (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → (Fin p → I) → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → I)) (hind : IndepFun e G μ)
    (T : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (c : GaussianHistory Θ I T → I → ℝ) (hc : Measurable c) :
    let H := gaussianObservedHistory (sourceCausalQueries f γ) e G T
    let E := sourceQueryGramEvent (sourceEnlargedQueries f T) a b
    (μ.restrict (H ⁻¹' E)).map
        (fun ω => (H ω, sourceCausalNormalizedField f γ T c (H ω, G ω))) =
      ((μ.map H).restrict E) ⊗ₘ sourceCausalNormalizedFieldKernel f hf γ T c hc := by
  dsimp only
  rw [sourceCausalNormalizedFieldKernel, historyMapKernel_compProd,
    ← source_current_gram_joint_law f hf hp γ γmin γmax hmin hγ
      μ e G he hG hnoise hind T a b ha hab,
    Measure.map_map (measurable_fst.prodMk (measurable_sourceCausalNormalizedField f hf γ T c hc))
      ((measurable_gaussianObservedHistory (sourceCausalQueries f γ)
        (measurable_sourceCausalQueries f hf γ) e G he hG T).prodMk hG)]
  rfl

/-- On the current Gram event the causal field kernel is the Gaussian law
with the actual stacked-regression mean and projected tensor residual. -/
theorem sourceCausalNormalizedFieldKernel_eq_stacked [Nonempty I]
    {p : ℕ} (hp : 3 ≤ p) (γ : (Fin p → I) → ℝ)
    (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (T : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (c : GaussianHistory Θ I T → I → ℝ) (hc : Measurable c)
    (θ : GaussianHistory Θ I T)
    (hθ : θ ∈ sourceQueryGramEvent (sourceEnlargedQueries f T) a b) :
    sourceCausalNormalizedFieldKernel f hf γ T c hc θ =
      (standardGaussianVector (Fin p → I)).map (fun g => fun i =>
        (Real.sqrt (Fintype.card I : ℝ))⁻¹ *
          ((sourceCausalQueries f γ T θ).mulVec
            ((gaussianRegression (gaussianHistoryStack (sourceCausalQueries f γ) T θ)).mulVec
              (gaussianHistoryResponses T θ)) i - c θ i +
            ((sourceCausalQueries f γ T θ *
              gaussianResidual (gaussianHistoryStack (sourceCausalQueries f γ) T θ)).mulVec g) i)) := by
  have hOld := source_query_gram_event_old f a b T θ hθ
  have hStack := source_history_stack_posDef f hp γ γmin γmax hmin hγ
    T θ a b ha hab hOld.1 hOld.2
  have hField : Measurable (fun g : (Fin p → I) → ℝ =>
      sourceCausalNormalizedField f γ T c (θ, g)) :=
    (measurable_sourceCausalNormalizedField f hf γ T c hc).comp
      (measurable_const.prodMk measurable_id)
  have hSample : Measurable (fun g : (Fin p → I) → ℝ =>
      (gaussianRegression (gaussianHistoryStack (sourceCausalQueries f γ) T θ)).mulVec
        (gaussianHistoryResponses T θ) +
      (gaussianResidual (gaussianHistoryStack (sourceCausalQueries f γ) T θ)).mulVec g) :=
    measurable_const.add (measurable_matrix_mulVec _)
  rw [sourceCausalNormalizedFieldKernel, historyMapKernel_apply,
    gaussian_history_kernel_stacked (sourceCausalQueries f γ)
      (measurable_sourceCausalQueries f hf γ) T θ hStack,
    Measure.map_map hField hSample]
  congr 1
  funext g i
  simp only [Function.comp_apply, sourceCausalNormalizedField, Matrix.mulVec_add,
    Pi.add_apply, Matrix.mulVec_mulVec]
  ring

/-- Queries and corrections may both be functions of corrected history.
Expressing them through raw history gives the actual corrected next field,
not a separately sampled substitute; the retained history determines all
corrected past rows through the measurable triangular transformation. -/
theorem source_corrected_current_gram_field_law
    {Ω : Type*} [MeasurableSpace Ω] [Nonempty I]
    (c : (t : ℕ) → GaussianHistory Θ I t → I → ℝ) (hc : ∀ t, Measurable (c t))
    {p : ℕ} (hp : 3 ≤ p) (γ : (Fin p → I) → ℝ)
    (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → (Fin p → I) → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → I)) (hind : IndepFun e G μ)
    (T : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let fr : (t : ℕ) → GaussianHistory Θ I t → I → ℝ :=
      fun t θ => f t (rawToCorrected c t θ)
    let hfr : ∀ t, Measurable (fr t) :=
      fun t => (hf t).comp (measurable_rawToCorrected c hc t)
    let H := fun t => gaussianObservedHistory (sourceCausalQueries fr γ) e G t
    let E := sourceQueryGramEvent (sourceEnlargedQueries fr T) a b
    (μ.restrict (H T ⁻¹' E)).map
        (fun ω => (H T ω, fun i => (Real.sqrt (Fintype.card I : ℝ))⁻¹ *
          (rawToCorrected c (T + 1) (H (T + 1) ω)).2 i)) =
      ((μ.map (H T)).restrict E) ⊗ₘ sourceCausalNormalizedFieldKernel fr hfr γ T
        (fun θ => c T (rawToCorrected c T θ))
        ((hc T).comp (measurable_rawToCorrected c hc T)) := by
  dsimp only
  exact source_current_gram_field_joint_law
    (fun t θ => f t (rawToCorrected c t θ))
    (fun t => (hf t).comp (measurable_rawToCorrected c hc t)) hp γ γmin γmax hmin hγ
    μ e G he hG hnoise hind T a b ha hab
    (fun θ => c T (rawToCorrected c T θ))
    ((hc T).comp (measurable_rawToCorrected c hc T))

end CausalField
end AmpLean
