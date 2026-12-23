import AmpLean.SourceCausalCoordinates
import AmpLean.CausalCorrections

/-! A deterministic sequence of causal coefficients defines a triangular
correction table. Along the corrected history each past correction uses only
queries available at its own time. `SourceCausalPopulation` identifies this
table for the population Onsager coefficients. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000

/-- Pad each past reaction by zero on the queries unavailable at that time. -/
def sourcePastReactionCoefficients {S : Type}
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ) :
    (t : ℕ) → GaussianStackIndex Unit t → GaussianStackIndex Unit t → S → ℝ
  | 0 => fun r => r.elim
  | t + 1 => fun r k => match r, k with
    | Sum.inl r, Sum.inl k => sourcePastReactionCoefficients β t r k
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl k => β t k
    | Sum.inr _, Sum.inr _ => 0

def sourceCausalReactionCoefficients {S : Type}
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ) (t : ℕ) :
    Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → S → ℝ
  | none => β t
  | some r => sourcePastReactionCoefficients β t r

section CausalReactions
variable {Θ I S : Type} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
variable (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (σ : I → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)

noncomputable def sourceCausalReaction (t : ℕ) (θ : GaussianHistory Θ I t) : I → ℝ :=
  fun i => ∑ r, sourceHistoryQueries f t θ i r * β t r (σ i)

noncomputable def sourceCausalReactionQueries :
    (t : ℕ) → GaussianHistory Θ I t → I → ℝ :=
  fun t θ => f t (rawToCorrected (sourceCausalReaction f σ β) t θ)

noncomputable def sourceCausalCorrectedRows (t : ℕ) (θ : GaussianHistory Θ I t) :
    Matrix I (GaussianStackIndex Unit t) ℝ :=
  sourceCausalRawRows t (rawToCorrected (sourceCausalReaction f σ β) t θ)

omit [Fintype I] [DecidableEq I] in
theorem measurable_sourceCausalReaction (hf : ∀ t, Measurable (f t)) (t : ℕ) :
    Measurable (sourceCausalReaction f σ β t) := by
  exact measurable_pi_lambda _ (fun i => Finset.measurable_sum _ (fun r _ =>
    (((measurable_pi_apply r).comp ((measurable_pi_apply i).comp
      (measurable_sourceHistoryQueries f hf t))).mul_const (β t r (σ i)))))

omit [Fintype I] [DecidableEq I] in
theorem measurable_sourceCausalReactionQueries (hf : ∀ t, Measurable (f t)) (t : ℕ) :
    Measurable (sourceCausalReactionQueries f σ β t) :=
  (hf t).comp (measurable_rawToCorrected _
    (measurable_sourceCausalReaction f σ β hf) t)

omit [Fintype I] [DecidableEq I] in
theorem measurable_sourceCausalCorrectedRows (hf : ∀ t, Measurable (f t)) (t : ℕ) :
    Measurable (sourceCausalCorrectedRows f σ β t) :=
  (measurable_sourceCausalRawRows t).comp (measurable_rawToCorrected _
    (measurable_sourceCausalReaction f σ β hf) t)

omit [MeasurableSpace Θ] [Fintype I] [DecidableEq I] in
theorem source_history_queries_corrected
    (c : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    sourceHistoryQueries (fun t θ => f t (rawToCorrected c t θ)) t θ =
      sourceHistoryQueries f t (rawToCorrected c t θ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      ext i r
      cases r with
      | inl r => exact congrFun (congrFun (ih θ.1) i) r
      | inr r => rfl

omit [MeasurableSpace Θ] [Fintype I] [DecidableEq I] in
/-- The raw stack is the actual corrected stack plus the lower-triangular
reaction table, not an assumed relation between separately supplied arrays. -/
theorem source_causal_raw_corrected_rows (t : ℕ) (θ : GaussianHistory Θ I t)
    (i : I) (r : GaussianStackIndex Unit t) :
    sourceCausalRawRows t θ i r =
      sourceCausalCorrectedRows f σ β t θ i r +
        ∑ k, sourceHistoryQueries (sourceCausalReactionQueries f σ β) t θ i k *
          sourcePastReactionCoefficients β t r k (σ i) := by
  induction t with
  | zero => exact r.elim
  | succ t ih =>
      cases r with
      | inl r =>
          change sourceCausalRawRows t θ.1 i r =
            sourceCausalCorrectedRows f σ β t θ.1 i r +
              ∑ k : GaussianStackIndex Unit t ⊕ Unit,
                (Matrix.fromCols
                  (sourceHistoryQueries (sourceCausalReactionQueries f σ β) t θ.1)
                  (fun i (_ : Unit) => sourceCausalReactionQueries f σ β t θ.1 i)) i k *
                    sourcePastReactionCoefficients β (t + 1) (Sum.inl r) k (σ i)
          simpa only [Fintype.sum_sum_type, sourcePastReactionCoefficients,
            Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Pi.zero_apply,
            mul_zero, Finset.sum_const_zero, add_zero] using ih θ.1 r
      | inr r =>
          cases r
          have hQ := source_history_queries_corrected f (sourceCausalReaction f σ β) t θ.1
          change θ.2 i =
            (θ.2 - sourceCausalReaction f σ β t
              (rawToCorrected (sourceCausalReaction f σ β) t θ.1)) i +
              ∑ k : GaussianStackIndex Unit t ⊕ Unit,
                (Matrix.fromCols
                  (sourceHistoryQueries (sourceCausalReactionQueries f σ β) t θ.1)
                  (fun i (_ : Unit) => sourceCausalReactionQueries f σ β t θ.1 i)) i k *
                    sourcePastReactionCoefficients β (t + 1) (Sum.inr ()) k (σ i)
          simp only [Fintype.sum_sum_type, sourceHistoryQueries,
            sourcePastReactionCoefficients, Matrix.fromCols_apply_inl,
            Matrix.fromCols_apply_inr, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, add_zero, Pi.sub_apply]
          change θ.2 i = θ.2 i - sourceCausalReaction f σ β t
            (rawToCorrected (sourceCausalReaction f σ β) t θ.1) i +
            ∑ k, sourceHistoryQueries (sourceCausalReactionQueries f σ β) t θ.1 i k *
              β t k (σ i)
          unfold sourceCausalReactionQueries
          rw [hQ]
          exact (sub_add_cancel (θ.2 i) (sourceCausalReaction f σ β t
            (rawToCorrected (sourceCausalReaction f σ β) t θ.1) i)).symm

variable [Fintype S] [DecidableEq S]

omit [MeasurableSpace Θ] [DecidableEq I] [Fintype S] [DecidableEq S] in
theorem source_causal_old_reaction_normalized
    (t : ℕ) (θ : GaussianHistory Θ I t) (ri : GaussianStackIndex Unit t × I) :
    normalizedQueryMatrix (sourceCausalRawRows t θ) ri.2 ri.1 =
      normalizedQueryMatrix (sourceCausalCorrectedRows f σ β t θ) ri.2 ri.1 +
        sourceReactionVector σ
          (fun r i => normalizedQueryMatrix
            (sourceCausalQueryMatrix (sourceCausalReactionQueries f σ β) t θ) i r)
          (sourceCausalReactionCoefficients β t) (some ri.1) ri.2 := by
  simp only [normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul,
    sourceReactionVector, sourceCausalReactionCoefficients, sourceCausalQueryMatrix,
    sourceNewQueryIndex, Matrix.submatrix_apply, sourceEnlargedQueries,
    Matrix.fromCols_apply_inl, Equiv.coe_fn_mk, id_eq]
  rw [source_causal_raw_corrected_rows f σ β t θ ri.2 ri.1, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  ring

omit [MeasurableSpace Θ] [DecidableEq I] [Fintype S] [DecidableEq S] in
theorem source_causal_new_reaction_normalized
    (t : ℕ) (θ : GaussianHistory Θ I t) (i : I) :
    (Real.sqrt (Fintype.card I : ℝ))⁻¹ *
        sourceCausalReaction f σ β t
          (rawToCorrected (sourceCausalReaction f σ β) t θ) i =
      sourceReactionVector σ
        (fun r i => normalizedQueryMatrix
          (sourceCausalQueryMatrix (sourceCausalReactionQueries f σ β) t θ) i r)
        (sourceCausalReactionCoefficients β t) none i := by
  simp only [sourceCausalReaction, sourceReactionVector, sourceCausalReactionCoefficients,
    normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul, sourceCausalQueryMatrix,
    sourceNewQueryIndex, Matrix.submatrix_apply, sourceEnlargedQueries,
    Matrix.fromCols_apply_inl, Equiv.coe_fn_mk, id_eq]
  unfold sourceCausalReactionQueries
  rw [source_history_queries_corrected]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

end CausalReactions
end AmpLean
