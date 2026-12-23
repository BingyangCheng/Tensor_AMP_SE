import AmpLean.SourceIdentifiedRows
import AmpLean.EuclideanRowMoments

/-! A full row consists of static coordinates and field-history coordinates.
The encoding below uses the Euclidean norm, not the product supremum norm. -/

open MeasureTheory

namespace AmpLean

noncomputable def euclideanHistoryEquiv (C R : Type*) [Fintype C] [Fintype R] :
    ((C → ℝ) × (R → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (C ⊕ R) :=
  ((LinearEquiv.sumArrowLequivProdArrow C R ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (C ⊕ R → ℝ)).symm).toContinuousLinearEquiv

theorem euclideanHistoryEquiv_static {C R : Type*} [Fintype C] [Fintype R]
    (e : C → ℝ) (w : R → ℝ) (c : C) :
    euclideanHistoryEquiv C R (e,w) (Sum.inl c) = e c := rfl

theorem euclideanHistoryEquiv_field {C R : Type*} [Fintype C] [Fintype R]
    (e : C → ℝ) (w : R → ℝ) (r : R) :
    euclideanHistoryEquiv C R (e,w) (Sum.inr r) = w r := rfl

theorem euclideanHistoryEquiv_norm_sq {C R : Type*} [Fintype C] [Fintype R]
    (e : C → ℝ) (w : R → ℝ) :
    ‖euclideanHistoryEquiv C R (e,w)‖^2 = (∑ c, (e c)^2) + ∑ r, (w r)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    euclideanHistoryEquiv_static, euclideanHistoryEquiv_field]

theorem euclideanHistoryEquiv_append_norm_sq {C R : Type*} [Fintype C] [Fintype R]
    (z : ((C → ℝ) × (R → ℝ)) × ℝ) :
    ‖euclideanHistoryEquiv C (Option R) (appendHistoryRow z)‖^2 =
      ‖euclideanHistoryEquiv C R z.1‖^2 + z.2^2 := by
  rcases z with ⟨⟨e,w⟩,b⟩
  simp only [appendHistoryRow, euclideanHistoryEquiv_norm_sq, Fintype.sum_option,
    Option.elim]
  ring

theorem boundedLipschitzRowLimit_euclideanHistory_iff
    {Θ D : ℕ → Type*} {C R : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [Fintype C] [Fintype R]
    (ν : (n : ℕ) → Measure (Θ n))
    (H : (n : ℕ) → Θ n → D n → (C → ℝ) × (R → ℝ))
    (ρ : Measure ((C → ℝ) × (R → ℝ))) :
    BoundedLipschitzRowLimit ν (fun n θ i => euclideanHistoryEquiv C R (H n θ i))
      (ρ.map (euclideanHistoryEquiv C R)) ↔ BoundedLipschitzRowLimit ν H ρ := by
  let e := euclideanHistoryEquiv C R
  constructor
  · intro h
    have hm := boundedLipschitzRowLimit_map _ _ _ h e.symm _ e.symm.lipschitz
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at hm
    have he : (e.symm ∘ e) = id := by funext x; exact e.symm_apply_apply x
    simpa only [he, Measure.map_id, e.symm_apply_apply] using hm
  · intro h
    exact boundedLipschitzRowLimit_map _ _ _ h e _ e.lipschitz

end AmpLean
