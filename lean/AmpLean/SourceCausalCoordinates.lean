import AmpLean.GaussianReindex
import AmpLean.SourceCurrentEvent
import AmpLean.SourceStepKernel

/-! Coordinates shared by the chronological causal source and the
old/new-query field kernel. Old responses are read from the actual history.
All matrix identities here precede any choice of reaction coefficients. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000

/-- The field kernel puts the new query at none; the chronological stack
appends it after the old queries. -/
def sourceNewQueryIndex (R : Type) : Option R ≃ R ⊕ Unit where
  toFun
    | none => Sum.inr ()
    | some r => Sum.inl r
  invFun
    | Sum.inl r => some r
    | Sum.inr _ => none
  left_inv r := by cases r <;> rfl
  right_inv r := by cases r with
    | inl r => rfl
    | inr r => cases r; rfl

section Coordinates
variable {Θ I : Type} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
variable (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)

def sourceCausalQueryMatrix (t : ℕ) (θ : GaussianHistory Θ I t) :
    Matrix I (Option (GaussianStackIndex Unit t)) ℝ :=
  (sourceEnlargedQueries f t θ).submatrix id (sourceNewQueryIndex _)

def sourceCausalRawRows (t : ℕ) (θ : GaussianHistory Θ I t) :
    Matrix I (GaussianStackIndex Unit t) ℝ :=
  fun i r => gaussianHistoryResponses t θ (sourceStackRowEquiv I t (r, i))

omit [Fintype I] [DecidableEq I] in
theorem measurable_sourceCausalRawRows (t : ℕ) :
    Measurable (sourceCausalRawRows (Θ := Θ) (I := I) t) := by
  induction t with
  | zero =>
      exact measurable_pi_lambda _ (fun i =>
        measurable_pi_lambda _ (fun r => r.elim))
  | succ t ih =>
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro r
      cases r with
      | inl r =>
          exact (((measurable_pi_apply r).comp
            ((measurable_pi_apply i).comp ih)).comp measurable_fst)
      | inr r => exact (measurable_pi_apply i).comp measurable_snd

omit [Fintype I] [DecidableEq I] in
theorem measurable_sourceCausalQueryMatrix (hf : ∀ t, Measurable (f t)) (t : ℕ) :
    Measurable (sourceCausalQueryMatrix f t) := by
  exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun r =>
    (measurable_pi_apply (sourceNewQueryIndex _ r)).comp
      ((measurable_pi_apply i).comp (measurable_sourceEnlargedQueries f hf t))))

omit [MeasurableSpace Θ] [DecidableEq I] in
theorem source_query_gram_event_reindex {R U : Type*}
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
    (F : Θ → Matrix I R ℝ) (e : U ≃ R) (a b : ℝ) (θ : Θ) :
    θ ∈ sourceQueryGramEvent (fun θ => (F θ).submatrix id e) a b ↔
      θ ∈ sourceQueryGramEvent F a b := by
  have hG : ((F θ).submatrix id e).transpose * (F θ).submatrix id e =
      ((F θ).transpose * F θ).submatrix e e := by
    rw [Matrix.transpose_submatrix]
    exact (Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id).symm
  simp only [sourceQueryGramEvent, Set.mem_setOf_eq]
  rw [hG]
  have hL : ((Fintype.card I : ℝ)⁻¹ • ((F θ).transpose * F θ) - a • 1).submatrix e e =
      (Fintype.card I : ℝ)⁻¹ • ((F θ).transpose * F θ).submatrix e e - a • 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, e.injective.eq_iff]
  have hU : (b • 1 - (Fintype.card I : ℝ)⁻¹ • ((F θ).transpose * F θ)).submatrix e e =
      b • 1 - (Fintype.card I : ℝ)⁻¹ • ((F θ).transpose * F θ).submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, e.injective.eq_iff]
  have h := and_congr
      (Matrix.posSemidef_submatrix_equiv
        (M := (Fintype.card I : ℝ)⁻¹ • ((F θ).transpose * F θ) - a • 1) e)
      (Matrix.posSemidef_submatrix_equiv
        (M := b • 1 - (Fintype.card I : ℝ)⁻¹ • ((F θ).transpose * F θ)) e)
  rw [hL, hU] at h
  exact h

omit [MeasurableSpace Θ] [DecidableEq I] in
theorem source_causal_gram_event (t : ℕ) (a b : ℝ) :
    sourceQueryGramEvent (sourceCausalQueryMatrix f t) a b =
      sourceQueryGramEvent (sourceEnlargedQueries f t) a b := by
  ext θ
  exact source_query_gram_event_reindex (sourceEnlargedQueries f t)
    (sourceNewQueryIndex _) a b θ

omit [MeasurableSpace Θ] in
theorem source_causal_old_response {p : ℕ} (γ : (Fin p → I) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    (gaussianHistoryStack (sourceCausalQueries f γ) t θ).submatrix
        (sourceStackRowEquiv I t) id =
      sourceResponseMatrix
        (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i (some r)) γ := by
  rw [source_history_stack_matrix, finiteSourceResponse_normalized]
  rfl

omit [MeasurableSpace Θ] in
theorem source_causal_new_response {p : ℕ} (γ : (Fin p → I) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    sourceCausalQueries f γ t θ =
      sourceNewResponse
        (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i r) γ := by
  have he := finiteSourceResponse_normalized (fun i (_ : Unit) => f t θ i) γ
  ext i u
  exact congrFun (congrFun he ((), i)) u

omit [MeasurableSpace Θ] in
theorem source_causal_fitted_response {p : ℕ} (γ : (Fin p → I) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    (gaussianRegression (gaussianHistoryStack (sourceCausalQueries f γ) t θ)).mulVec
        (gaussianHistoryResponses t θ) =
      (gaussianRegression (sourceResponseMatrix
        (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i (some r)) γ)).mulVec
        (fun ri => sourceCausalRawRows t θ ri.2 ri.1) := by
  rw [← source_causal_old_response]
  exact (gaussianRegression_reindex_mulVec _ (sourceStackRowEquiv I t) _).symm

omit [MeasurableSpace Θ] in
theorem source_causal_residual {p : ℕ} (γ : (Fin p → I) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    gaussianResidual (gaussianHistoryStack (sourceCausalQueries f γ) t θ) =
      gaussianResidual (sourceResponseMatrix
        (fun r i => normalizedQueryMatrix (sourceCausalQueryMatrix f t θ) i (some r)) γ) := by
  rw [← source_causal_old_response]
  exact (gaussianResidual_reindex _ (sourceStackRowEquiv I t)).symm

end Coordinates
end AmpLean
