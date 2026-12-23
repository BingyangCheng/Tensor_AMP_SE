import AmpLean.SourceCausalReactions
import AmpLean.GaussianHistoryPrefix

/-! Euclidean rows of actual causal histories. Static coordinates are
read from the original covariate object, and field coordinates are the
chronological response stack. Prefix identities yield the full old/new
query representation rather than assuming it at every time. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1000000

def gaussianHistoryInitial {Θ I : Type} : (t : ℕ) → GaussianHistory Θ I t → Θ
  | 0 => id
  | t + 1 => fun θ => gaussianHistoryInitial t θ.1

theorem measurable_gaussianHistoryInitial {Θ I : Type} [MeasurableSpace Θ] (t : ℕ) :
    Measurable (gaussianHistoryInitial (Θ := Θ) (I := I) t) := by
  induction t with
  | zero => exact measurable_id
  | succ t ih => exact ih.comp measurable_fst

theorem gaussianHistoryInitial_rawToCorrected {Θ I : Type}
    (c : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    gaussianHistoryInitial t (rawToCorrected c t θ) = gaussianHistoryInitial t θ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih θ.1

section Rows
variable {Θ I S : Type} {C : S → Type*} [MeasurableSpace Θ]
    [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → I → C s → ℝ)

noncomputable def sourceHistoryRow (s : S) (t : ℕ) (θ : GaussianHistory Θ I t) (i : I) :
    EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) :=
  euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t)
    (e s (gaussianHistoryInitial t θ) i, sourceCausalRawRows t θ i)

theorem measurable_sourceHistoryRow
    (he : ∀ s i, Measurable (fun θ => e s θ i)) (s : S) (t : ℕ) (i : I) :
    Measurable (fun θ => sourceHistoryRow e s t θ i) := by
  exact (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t)).continuous.measurable.comp
    (((he s i).comp (measurable_gaussianHistoryInitial t)).prodMk
      ((measurable_pi_apply i).comp (measurable_sourceCausalRawRows t)))

omit [MeasurableSpace Θ] in
theorem sourceHistoryRow_field (s : S) (t : ℕ) (θ : GaussianHistory Θ I t)
    (i : I) (r : GaussianStackIndex Unit t) :
    sourceHistoryRow e s t θ i (Sum.inr r) = sourceCausalRawRows t θ i r := rfl

omit [MeasurableSpace Θ] in
theorem sourceHistoryRow_prefix (s : S) (t : ℕ) (θ : GaussianHistory Θ I (t + 1)) (i : I) :
    euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t) (GaussianStackIndex Unit (t + 1))
        Sum.inl (sourceHistoryRow e s (t + 1) θ i) = sourceHistoryRow e s t θ.1 i := by
  ext r
  cases r <;> rfl

omit [MeasurableSpace Θ] in
theorem sourceHistoryRow_append (s : S) (t : ℕ) (θ : GaussianHistory Θ I (t + 1)) (i : I) :
    euclideanHistoryRestrict (C s) (Option (GaussianStackIndex Unit t))
        (GaussianStackIndex Unit (t + 1)) (sourceNewQueryIndex _)
        (sourceHistoryRow e s (t + 1) θ i) =
      euclideanHistoryEquiv (C s) (Option (GaussianStackIndex Unit t))
        (appendHistoryRow
          ((euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t)).symm
            (sourceHistoryRow e s t θ.1 i), θ.2 i)) := by
  ext r
  cases r with
  | inl r => rfl
  | inr r => cases r <;> rfl

variable (σ : I → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)

noncomputable def sourceRowQueries (t : ℕ) (θ : GaussianHistory Θ I t) (i : I) : ℝ :=
  φ t (σ i) none (sourceHistoryRow e (σ i) t θ i)

theorem measurable_sourceRowQueries
    (he : ∀ s i, Measurable (fun θ => e s θ i))
    (hφ : ∀ t s l, Measurable (φ t s l)) (t : ℕ) :
    Measurable (sourceRowQueries e σ φ t) := by
  exact measurable_pi_lambda _ (fun i => (hφ t (σ i) none).comp
    (measurable_sourceHistoryRow e he (σ i) t i))

variable (hprefix : ∀ t s l x,
    φ (t + 1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
      φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
        (GaussianStackIndex Unit (t + 1)) Sum.inl x))

include hprefix in
omit [MeasurableSpace Θ] in
theorem source_history_queries_row_representation (t : ℕ) (θ : GaussianHistory Θ I t)
    (i : I) (r : GaussianStackIndex Unit t) :
    sourceHistoryQueries (sourceRowQueries e σ φ) t θ i r =
      φ t (σ i) (some r) (sourceHistoryRow e (σ i) t θ i) := by
  induction t with
  | zero => exact r.elim
  | succ t ih =>
      cases r with
      | inl r =>
          change sourceHistoryQueries (sourceRowQueries e σ φ) t θ.1 i r = _
          rw [ih]
          simpa only [sourceNewQueryIndex, Equiv.coe_fn_mk, sourceHistoryRow_prefix] using
            (hprefix t (σ i) (some r) (sourceHistoryRow e (σ i) (t + 1) θ i)).symm
      | inr r =>
          cases r
          change φ t (σ i) none (sourceHistoryRow e (σ i) t θ.1 i) = _
          simpa only [sourceNewQueryIndex, Equiv.coe_fn_mk, sourceHistoryRow_prefix] using
            (hprefix t (σ i) none (sourceHistoryRow e (σ i) (t + 1) θ i)).symm

include hprefix in
omit [MeasurableSpace Θ] in
theorem source_query_matrix_row_representation (t : ℕ) (θ : GaussianHistory Θ I t)
    (i : I) (l : Option (GaussianStackIndex Unit t)) :
    sourceCausalQueryMatrix (sourceRowQueries e σ φ) t θ i l =
      φ t (σ i) l (sourceHistoryRow e (σ i) t θ i) := by
  cases l with
  | none => rfl
  | some r => exact source_history_queries_row_representation e σ φ hprefix t θ i r

variable (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)

noncomputable def sourceCorrectedHistoryRow (s : S) (t : ℕ)
    (θ : GaussianHistory Θ I t) (i : I) : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) :=
  sourceHistoryRow e s t (rawToCorrected (sourceCausalReaction (sourceRowQueries e σ φ) σ β) t θ) i

theorem measurable_sourceCorrectedHistoryRow
    (he : ∀ s i, Measurable (fun θ => e s θ i))
    (hφ : ∀ t s l, Measurable (φ t s l)) (s : S) (t : ℕ) (i : I) :
    Measurable (fun θ => sourceCorrectedHistoryRow e σ φ β s t θ i) :=
  (measurable_sourceHistoryRow e he s t i).comp
    (measurable_rawToCorrected _
      (measurable_sourceCausalReaction _ σ β (measurable_sourceRowQueries e σ φ he hφ)) t)

include hprefix in
omit [MeasurableSpace Θ] in
theorem source_corrected_query_row_representation (t : ℕ) (θ : GaussianHistory Θ I t)
    (i : I) (l : Option (GaussianStackIndex Unit t)) :
    sourceCausalQueryMatrix (sourceCausalReactionQueries (sourceRowQueries e σ φ) σ β) t θ i l =
      φ t (σ i) l (sourceCorrectedHistoryRow e σ φ β (σ i) t θ i) := by
  cases l with
  | none => rfl
  | some r =>
      change sourceHistoryQueries (sourceCausalReactionQueries (sourceRowQueries e σ φ) σ β)
        t θ i r = _
      unfold sourceCausalReactionQueries
      rw [source_history_queries_corrected]
      exact source_history_queries_row_representation e σ φ hprefix t _ i r

omit [MeasurableSpace Θ] in
theorem source_corrected_history_field (s : S) (t : ℕ) (θ : GaussianHistory Θ I t)
    (i : I) (r : GaussianStackIndex Unit t) :
    sourceCorrectedHistoryRow e σ φ β s t θ i (Sum.inr r) =
      sourceCausalCorrectedRows (sourceRowQueries e σ φ) σ β t θ i r := rfl

omit [MeasurableSpace Θ] in
theorem source_corrected_history_append (s : S) (t : ℕ) (θ : GaussianHistory Θ I (t + 1)) (i : I) :
    euclideanHistoryRestrict (C s) (Option (GaussianStackIndex Unit t))
        (GaussianStackIndex Unit (t + 1)) (sourceNewQueryIndex _)
        (sourceCorrectedHistoryRow e σ φ β s (t + 1) θ i) =
      euclideanHistoryEquiv (C s) (Option (GaussianStackIndex Unit t))
        (appendHistoryRow
          ((euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t)).symm
            (sourceCorrectedHistoryRow e σ φ β s t θ.1 i),
          (rawToCorrected (sourceCausalReaction (sourceRowQueries e σ φ) σ β) (t + 1) θ).2 i)) :=
  sourceHistoryRow_append e s t _ i

end Rows
end AmpLean
