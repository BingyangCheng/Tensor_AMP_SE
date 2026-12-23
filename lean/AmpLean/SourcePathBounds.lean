import AmpLean.SourceCorrectedStability
import AmpLean.SourceCausalRows

/-! Deterministic finite-horizon localization for the actual corrected source
path. Query growth is derived from the row-map Lipschitz assumption. The
remaining inputs are the static-row norm, row-map values at zero, reaction
coefficient bounds, and the common tensor event. -/

open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem sourceNormalizedJoinedRows_bound {D R : Type*} {C : D → Type*}
    [Fintype D] [Fintype R] [∀ i, Fintype (C i)]
    (e : (i : D) → C i → ℝ) (w : R → D → ℝ) :
    ‖sourceNormalizedVector (fun i => ‖euclideanHistoryEquiv (C i) R (e i,fun r => w r i)‖)‖ ≤
      ‖sourceNormalizedVector (fun i => ‖(WithLp.equiv 2 (C i → ℝ)).symm (e i)‖)‖ +
        ∑ r, ‖sourceNormalizedVector (w r)‖ := by
  let a := ‖sourceNormalizedVector (fun i => ‖(WithLp.equiv 2 (C i → ℝ)).symm (e i)‖)‖
  let b := ∑ r, ‖sourceNormalizedVector (w r)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have he : ‖sourceNormalizedVector (fun i => ‖euclideanHistoryEquiv (C i) R (e i,fun r => w r i)‖)‖^2 =
      a^2 + ∑ r, ‖sourceNormalizedVector (w r)‖^2 := by
    dsimp [a]
    simp_rw [sourceNormalizedVector_norm_sq, euclideanHistoryEquiv_norm_sq,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  have hs : (∑ r, ‖sourceNormalizedVector (w r)‖^2) ≤ b^2 := by
    simpa [b] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset R))
        (f := fun r => ‖sourceNormalizedVector (w r)‖)
        (fun _ _ => norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg ha hb)).mp
  rw [he]
  nlinarith [mul_nonneg ha hb]

noncomputable def sourceHistoryFieldSize {Θ D : Type} [Fintype D]
    (t : ℕ) (θ : GaussianHistory Θ D t) : ℝ :=
  ∑ r, ‖sourceNormalizedVector (fun i => sourceCausalRawRows t θ i r)‖

noncomputable def sourceHistoryQuerySize {Θ D : Type} [Fintype D]
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ D t) : ℝ :=
  ∑ r, ‖sourceNormalizedVector (fun i => sourceHistoryQueries f t θ i r)‖

noncomputable def sourceHistorySize {Θ D : Type} [Fintype D]
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ D t) : ℝ :=
  sourceHistoryFieldSize t θ + sourceHistoryQuerySize f t θ

theorem sourceHistorySize_nonneg {Θ D : Type} [Fintype D]
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ D t) : 0 ≤ sourceHistorySize f t θ := by
  unfold sourceHistorySize sourceHistoryFieldSize sourceHistoryQuerySize
  positivity

theorem sourceHistorySize_succ {Θ D : Type} [Fintype D]
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ D t) (b : D → ℝ) :
    sourceHistorySize f (t+1) (θ,b) = sourceHistorySize f t θ +
      ‖sourceNormalizedVector (f t θ)‖ + ‖sourceNormalizedVector b‖ := by
  have hf : sourceHistoryFieldSize (t+1) (θ,b) =
      sourceHistoryFieldSize t θ + ‖sourceNormalizedVector b‖ := by
    have hinl (r : GaussianStackIndex Unit t) (i : D) :
        sourceStackRowEquiv D (t+1) (Sum.inl r, i) =
          Sum.inl (sourceStackRowEquiv D t (r, i)) := by
      rfl
    have hinr (u : Unit) (i : D) :
        sourceStackRowEquiv D (t+1) (Sum.inr u, i) = Sum.inr i := by
      cases u
      rfl
    unfold sourceHistoryFieldSize
    change (∑ r : GaussianStackIndex Unit t ⊕ Unit,
      ‖sourceNormalizedVector (fun i => sourceCausalRawRows (t+1) (θ,b) i r)‖) = _
    rw [Fintype.sum_sum_type]
    simp [sourceCausalRawRows, hinl, hinr, gaussianHistoryResponses]
  have hq : sourceHistoryQuerySize f (t+1) (θ,b) =
      sourceHistoryQuerySize f t θ + ‖sourceNormalizedVector (f t θ)‖ := by
    unfold sourceHistoryQuerySize
    change (∑ r : GaussianStackIndex Unit t ⊕ Unit,
      ‖sourceNormalizedVector (fun i => sourceHistoryQueries f (t+1) (θ,b) i r)‖) = _
    rw [Fintype.sum_sum_type]
    simp [sourceHistoryQueries]
  simp only [sourceHistorySize, hf, hq]
  ring

theorem sourceRowQueries_growth_bound {Θ D S : Type} {C : S → Type*}
    [Fintype D] [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ D t) (K : ℝ≥0)
    (hφ : ∀ s, LipschitzWith K (φ t s none)) :
    ‖sourceNormalizedVector (sourceRowQueries e σ φ t θ)‖ ≤
      (K : ℝ) *
        (‖sourceNormalizedVector (fun i => ‖(WithLp.equiv 2 (C (σ i) → ℝ)).symm
          (e (σ i) (gaussianHistoryInitial t θ) i)‖)‖ + sourceHistoryFieldSize t θ) +
        ‖sourceNormalizedVector (fun i => φ t (σ i) none 0)‖ := by
  have h := sourceNormalizedRowMap_growth (fun i => φ t (σ i) none) K
    (fun i => hφ (σ i)) (fun i => sourceHistoryRow e (σ i) t θ i)
  apply h.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  exact sourceNormalizedJoinedRows_bound
    (fun i => e (σ i) (gaussianHistoryInitial t θ) i)
    (fun r i => sourceCausalRawRows t θ i r)

noncomputable def sourceCorrectedPath {Θ D S : Type} [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e : Θ) : (t : ℕ) → GaussianHistory Θ D t
  | 0 => e
  | t+1 => (sourceCorrectedPath f σ β γ G e t,
      sourceCorrectedResponse f σ β γ G t (sourceCorrectedPath f σ β γ G e t))

theorem sourceCorrectedPath_eq_observed {Θ D S : Type} [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e : Θ) (t : ℕ) :
    sourceCorrectedPath f σ β γ G e t =
      rawToCorrected (sourceCausalReaction f σ β) t
        (gaussianObservedHistory (sourceCausalQueries (sourceCausalReactionQueries f σ β) γ)
          (fun _ : Unit => e) (fun _ => G) t ()) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (sourceCorrectedPath f σ β γ G e t,
        sourceCorrectedResponse f σ β γ G t (sourceCorrectedPath f σ β γ G e t)) = _
      rw [ih]
      exact (sourceCorrectedResponse_history_update f σ β γ
        (fun _ : Unit => e) (fun _ => G) t ()).symm

theorem sourceCorrectedPath_initial {Θ D S : Type} [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e : Θ) (t : ℕ) :
    gaussianHistoryInitial t (sourceCorrectedPath f σ β γ G e t) = e := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

noncomputable def sourcePathRadius (p : ℕ) (L B K E Z : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => let r := sourcePathRadius p L B K E Z t
           let q := K*(E+r)+Z
           r + q + ((p : ℝ)*L*q^(p-1)+B*r)

theorem sourcePathRadius_nonneg (p : ℕ) (L B K E Z : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (t : ℕ) :
    0 ≤ sourcePathRadius p L B K E Z t := by
  induction t with
  | zero => rfl
  | succ t ih => dsimp [sourcePathRadius]; positivity

/-- A deterministic radius for the complete finite path, derived from the
row maps and the actual Onsager update. The radius is independent of d. -/
theorem sourceCorrectedPath_radius_bound
    {Θ D S : Type} {C : S → Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    [∀ s, Fintype (C s)] {p : ℕ}
    (hp : 0 < p) (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e0 : Θ) (T : ℕ)
    (K : ℝ≥0) (E Z L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hφ : ∀ t < T, ∀ s, LipschitzWith K (φ t s none))
    (hzero : ∀ t < T, ‖sourceNormalizedVector (fun i => φ t (σ i) none 0)‖ ≤ Z)
    (he : ‖sourceNormalizedVector (fun i => ‖(WithLp.equiv 2 (C (σ i) → ℝ)).symm
      (e (σ i) e0 i)‖)‖ ≤ E)
    (hβ : ∀ t < T, ∀ r s, |β t r s| ≤ B)
    (hG : ‖orderedTensorForm (fun w => γ w*G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ)) :
    ∀ t ≤ T, sourceHistorySize (sourceRowQueries e σ φ) t
      (sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 t) ≤
        sourcePathRadius p L B K E Z t := by
  let f := sourceRowQueries e σ φ
  let H := sourceCorrectedPath f σ β γ G e0
  intro t
  induction t with
  | zero =>
      intro ht
      simp [sourceHistorySize, sourceHistoryFieldSize, sourceHistoryQuerySize,
        sourcePathRadius, GaussianStackIndex]
  | succ t ih =>
      intro ht
      have htT : t < T := by omega
      have hi := ih (by omega)
      change sourceHistorySize f t (H t) ≤ sourcePathRadius p L B K E Z t at hi
      let r := sourcePathRadius p L B K E Z t
      let q := (K : ℝ)*(E+r)+Z
      have hfields : sourceHistoryFieldSize t (H t) ≤ r := by
        have hq : 0 ≤ sourceHistoryQuerySize f t (H t) :=
          Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        dsimp [sourceHistorySize] at hi
        linarith
      have hqueries : sourceHistoryQuerySize f t (H t) ≤ r := by
        have hf : 0 ≤ sourceHistoryFieldSize t (H t) :=
          Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        dsimp [sourceHistorySize] at hi
        linarith
      have hq : ‖sourceNormalizedVector (f t (H t))‖ ≤ q := by
        have hg := sourceRowQueries_growth_bound e σ φ t (H t) K (hφ t htT)
        rw [show gaussianHistoryInitial t (H t) = e0 from
          sourceCorrectedPath_initial f σ β γ G e0 t] at hg
        apply hg.trans
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hfields) K.coe_nonneg)
          (hzero t htT)
      have hb := sourceCorrectedResponse_bound hp f σ β γ G t (H t) q L B hL hB hq hG (hβ t htT)
      have hb' : ‖sourceNormalizedVector (sourceCorrectedResponse f σ β γ G t (H t))‖ ≤
          (p : ℝ)*L*q^(p-1)+B*r :=
        hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hqueries hB) _)
      change sourceHistorySize f (t+1) (H (t+1)) ≤ _
      change sourceHistorySize f (t+1) (H t,sourceCorrectedResponse f σ β γ G t (H t)) ≤ _
      rw [sourceHistorySize_succ]
      exact add_le_add (add_le_add hi hq) hb'

end AmpLean
