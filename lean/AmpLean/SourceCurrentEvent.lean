import AmpLean.GaussianCurrentEvent
import AmpLean.SourceGramStack
import AmpLean.SourceHistoryInnovationCoupling

/-! The original source query-Gram event is closed under taking the preceding
history. D.3 therefore yields a posterior joint law for the actual causal
source on the current event, without assuming that law or a positive lower
bound on the probability of the event. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000

section SourceCurrent
variable {Θ I : Type} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
variable (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (hf : ∀ t, Measurable (f t))

omit [Fintype I] [DecidableEq I] in
include hf in
theorem measurable_sourceHistoryQueries (t : ℕ) :
    Measurable (sourceHistoryQueries f t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro r
      cases r with
      | inl r => exact (((measurable_pi_apply r).comp
          ((measurable_pi_apply i).comp ih)).comp measurable_fst)
      | inr r => exact ((measurable_pi_apply i).comp (hf t)).comp measurable_fst

omit [Fintype I] [DecidableEq I] in
include hf in
theorem measurable_sourceEnlargedQueries (t : ℕ) :
    Measurable (sourceEnlargedQueries f t) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro r
  cases r with
  | inl r =>
      exact (measurable_pi_apply r).comp
        ((measurable_pi_apply i).comp (measurable_sourceHistoryQueries f hf t))
  | inr r => exact (measurable_pi_apply i).comp (hf t)

omit [MeasurableSpace Θ] [DecidableEq I] in
/-- Removing the new query preserves both bounds, including at time zero
when the old query matrix has no columns. -/
theorem source_query_gram_event_old (a b : ℝ) (t : ℕ)
    (θ : GaussianHistory Θ I t)
    (h : θ ∈ sourceQueryGramEvent (sourceEnlargedQueries f t) a b) :
    θ ∈ sourceQueryGramEvent (sourceHistoryQueries f t) a b := by
  constructor
  · have hs := h.1.submatrix (Sum.inl : GaussianStackIndex Unit t →
        GaussianStackIndex Unit t ⊕ Unit)
    convert hs using 1
    ext r u
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, sourceEnlargedQueries,
      Matrix.fromCols_apply_inl, Matrix.one_apply, Sum.inl.injEq]
  · have hs := h.2.submatrix (Sum.inl : GaussianStackIndex Unit t →
        GaussianStackIndex Unit t ⊕ Unit)
    convert hs using 1
    ext r u
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, sourceEnlargedQueries,
      Matrix.fromCols_apply_inl, Matrix.one_apply, Sum.inl.injEq]

omit [MeasurableSpace Θ] [DecidableEq I] in
/-- The old query matrix at time t+1 is the enlarged matrix at time t, so
the current event implies the preceding event for every supplied history. -/
theorem source_query_gram_event_prefix (a b : ℝ) (t : ℕ)
    (θ : GaussianHistory Θ I (t + 1))
    (h : θ ∈ sourceQueryGramEvent (sourceEnlargedQueries f (t + 1)) a b) :
    θ.1 ∈ sourceQueryGramEvent (sourceEnlargedQueries f t) a b :=
  source_query_gram_event_old f a b (t + 1) θ h

/-- Current query-Gram bounds imply the required causal posterior for the
same tensor used at all times. The history marginal is its actual law. -/
theorem source_current_gram_joint_law {Ω : Type*} [MeasurableSpace Ω] [Nonempty I]
    {p : ℕ} (hp : 3 ≤ p) (γ : (Fin p → I) → ℝ)
    (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → (Fin p → I) → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → I)) (hind : IndepFun e G μ)
    (T : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let H := gaussianObservedHistory (sourceCausalQueries f γ) e G T
    let E := sourceQueryGramEvent (sourceEnlargedQueries f T) a b
    (μ.restrict (H ⁻¹' E)).map (fun ω => (H ω, G ω)) =
      ((μ.map H).restrict E) ⊗ₘ
        (gaussianHistoryBelief (sourceCausalQueries f γ)
          (measurable_sourceCausalQueries f hf γ) T).kernel := by
  dsimp only
  apply gaussian_current_event_joint_law (sourceCausalQueries f γ)
    (measurable_sourceCausalQueries f hf γ)
    (fun t => sourceQueryGramEvent (sourceEnlargedQueries f t) a b)
    μ e G he hG hnoise hind T
    (fun t => measurableSet_sourceQueryGramEvent _
      (measurable_sourceEnlargedQueries f hf t) a b)
    (source_query_gram_event_prefix f a b)
  intro t ht θ hθ
  exact (source_history_innovation_d3 f hp hf γ γmin γmax hmin hγ
    t θ a b ha hab hθ.1 hθ.2).isUnit

end SourceCurrent
end AmpLean
