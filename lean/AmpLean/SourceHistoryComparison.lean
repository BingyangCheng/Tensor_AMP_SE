import AmpLean.SourcePathBounds

/-! Chronological discrepancies for the actual source histories. Both field
and query errors are retained, so the finite Onsager sum is controlled without
requiring a contractive update or an invertible history covariance. -/

open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

noncomputable def sourceHistoryFieldError {Θ D : Type} [Fintype D]
    (t : ℕ) (θ θ' : GaussianHistory Θ D t) : ℝ :=
  ∑ r, ‖sourceNormalizedVector (fun i => sourceCausalRawRows t θ i r - sourceCausalRawRows t θ' i r)‖

noncomputable def sourceHistoryQueryError {Θ D : Type} [Fintype D]
    (f f' : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t) : ℝ :=
  ∑ r, ‖sourceNormalizedVector (fun i => sourceHistoryQueries f t θ i r - sourceHistoryQueries f' t θ' i r)‖

noncomputable def sourceHistoryError {Θ D : Type} [Fintype D]
    (f f' : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t) : ℝ :=
  sourceHistoryFieldError t θ θ' + sourceHistoryQueryError f f' t θ θ'

theorem sourceHistoryError_bounds {Θ D : Type} [Fintype D]
    (f f' : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t) :
    0 ≤ sourceHistoryError f f' t θ θ' ∧
    sourceHistoryFieldError t θ θ' ≤ sourceHistoryError f f' t θ θ' ∧
    sourceHistoryQueryError f f' t θ θ' ≤ sourceHistoryError f f' t θ θ' := by
  have hf : 0 ≤ sourceHistoryFieldError t θ θ' := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hq : 0 ≤ sourceHistoryQueryError f f' t θ θ' := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  unfold sourceHistoryError
  exact ⟨add_nonneg hf hq, le_add_of_nonneg_right hq, le_add_of_nonneg_left hf⟩

theorem sourceHistoryError_succ {Θ D : Type} [Fintype D]
    (f f' : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t) (b b' : D → ℝ) :
    sourceHistoryError f f' (t+1) (θ,b) (θ',b') = sourceHistoryError f f' t θ θ' +
      ‖sourceNormalizedVector (f t θ-f' t θ')‖ + ‖sourceNormalizedVector (b-b')‖ := by
  have hf : sourceHistoryFieldError (t+1) (θ,b) (θ',b') =
      sourceHistoryFieldError t θ θ' + ‖sourceNormalizedVector (b-b')‖ := by
    have hinl (r : GaussianStackIndex Unit t) (i : D) :
        sourceStackRowEquiv D (t+1) (Sum.inl r,i) = Sum.inl (sourceStackRowEquiv D t (r,i)) := rfl
    have hinr (u : Unit) (i : D) :
        sourceStackRowEquiv D (t+1) (Sum.inr u,i) = Sum.inr i := by cases u; rfl
    unfold sourceHistoryFieldError
    change (∑ r : GaussianStackIndex Unit t ⊕ Unit,
      ‖sourceNormalizedVector (fun i => sourceCausalRawRows (t+1) (θ,b) i r -
        sourceCausalRawRows (t+1) (θ',b') i r)‖) = _
    rw [Fintype.sum_sum_type]
    simp [sourceCausalRawRows, hinl, hinr, gaussianHistoryResponses, Pi.sub_def]
  have hq : sourceHistoryQueryError f f' (t+1) (θ,b) (θ',b') =
      sourceHistoryQueryError f f' t θ θ' + ‖sourceNormalizedVector (f t θ-f' t θ')‖ := by
    unfold sourceHistoryQueryError
    change (∑ r : GaussianStackIndex Unit t ⊕ Unit,
      ‖sourceNormalizedVector (fun i => sourceHistoryQueries f (t+1) (θ,b) i r -
        sourceHistoryQueries f' (t+1) (θ',b') i r)‖) = _
    rw [Fintype.sum_sum_type]
    simp [sourceHistoryQueries, Pi.sub_def]
  simp only [sourceHistoryError, hf, hq]
  ring

theorem sourceHistoryRow_sub_bound {Θ D S : Type} {C : S → Type*}
    [Fintype D] [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t)
    (he : gaussianHistoryInitial t θ = gaussianHistoryInitial t θ') :
    ‖sourceNormalizedVector (fun i =>
      ‖sourceHistoryRow e (σ i) t θ i - sourceHistoryRow e (σ i) t θ' i‖)‖ ≤
      sourceHistoryFieldError t θ θ' := by
  have hid (i : D) : sourceHistoryRow e (σ i) t θ i - sourceHistoryRow e (σ i) t θ' i =
      euclideanHistoryEquiv (C (σ i)) (GaussianStackIndex Unit t)
        (0,fun r => sourceCausalRawRows t θ i r-sourceCausalRawRows t θ' i r) := by
    ext u
    cases u with
    | inl c =>
      change e (σ i) (gaussianHistoryInitial t θ) i c -
        e (σ i) (gaussianHistoryInitial t θ') i c = 0
      rw [he, sub_self]
    | inr r => rfl
  simp_rw [hid]
  have h := sourceNormalizedJoinedRows_bound (fun i => (0 : C (σ i) → ℝ))
    (fun r i => sourceCausalRawRows t θ i r-sourceCausalRawRows t θ' i r)
  have hz : sourceNormalizedVector (fun _ : D => (0 : ℝ)) = 0 := by
    ext i
    simp [sourceNormalizedVector]
  simpa [sourceHistoryFieldError, hz] using h

theorem sourceRowQueries_sub_bound {Θ D S : Type} {C : S → Type*}
    [Fintype D] [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (t : ℕ) (θ θ' : GaussianHistory Θ D t) (K : ℝ≥0)
    (hφ : ∀ s, LipschitzWith K (φ t s none))
    (he : gaussianHistoryInitial t θ = gaussianHistoryInitial t θ') :
    ‖sourceNormalizedVector (sourceRowQueries e σ φ t θ-sourceRowQueries e σ φ t θ')‖ ≤
      (K : ℝ)*sourceHistoryFieldError t θ θ' := by
  exact (sourceNormalizedRowMap_sub_bound (fun i => φ t (σ i) none) K
    (fun i => hφ (σ i)) (fun i => sourceHistoryRow e (σ i) t θ i)
      (fun i => sourceHistoryRow e (σ i) t θ' i)).trans
    (mul_le_mul_of_nonneg_left (sourceHistoryRow_sub_bound e σ t θ θ' he) K.coe_nonneg)

theorem sourceCorrectedPath_size_monotone {Θ D S : Type}
    [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e : Θ) :
    Monotone (fun t => sourceHistorySize f t (sourceCorrectedPath f σ β γ G e t)) := by
  apply monotone_nat_of_le_succ
  intro t
  change sourceHistorySize f t _ ≤ sourceHistorySize f (t+1) (_, _)
  rw [sourceHistorySize_succ]
  linarith [norm_nonneg (sourceNormalizedVector (f t (sourceCorrectedPath f σ β γ G e t))),
    norm_nonneg (sourceNormalizedVector
      (sourceCorrectedResponse f σ β γ G t (sourceCorrectedPath f σ β γ G e t)))]

theorem sourceCorrectedPath_query_le_final_size {Θ D S : Type}
    [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e : Θ) (t T : ℕ) (ht : t < T) :
    ‖sourceNormalizedVector (f t (sourceCorrectedPath f σ β γ G e t))‖ ≤
      sourceHistorySize f T (sourceCorrectedPath f σ β γ G e T) := by
  apply le_trans _ (sourceCorrectedPath_size_monotone f σ β γ G e (Nat.succ_le_of_lt ht))
  change _ ≤ sourceHistorySize f (t+1) (_, _)
  rw [sourceHistorySize_succ]
  linarith [sourceHistorySize_nonneg f t (sourceCorrectedPath f σ β γ G e t),
    norm_nonneg (sourceNormalizedVector
      (sourceCorrectedResponse f σ β γ G t (sourceCorrectedPath f σ β γ G e t)))]

end AmpLean
