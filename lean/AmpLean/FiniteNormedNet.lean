import Mathlib

/-!
Finite nets with an exponential-in-dimension cardinality bound. The radius
and entropy constants are independent of the ambient dimension. These nets
will control all tensor queries at once, including noise-dependent queries.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AmpLean

theorem separated_unit_ball_card_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (hm : 0 < m) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (m : ℝ)⁻¹ ≤ ‖x - y‖) :
    s.card ≤ (2 * m + 1) ^ Module.finrank ℝ E := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := (2 * (m : ℝ))⁻¹
  let ρ : ℝ := 1 + δ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have htwo : δ + δ = (m : ℝ)⁻¹ := by
    dsimp [δ]
    rw [mul_inv_rev]
    ring
  have D : Set.Pairwise (s : Set E) (fun x y => Disjoint (ball x δ) (ball y δ)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm, htwo]
    exact hsep x hx y hy hxy
  have A : (⋃ x ∈ s, ball x δ) ⊆ ball (0 : E) ρ := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    dsimp [ρ]
    linarith [hs x hx]
  have hv : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ Module.finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ (⋃ x ∈ s, ball x δ) := by
        rw [measure_biUnion_finset D fun _ _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) ρ) := measure_mono A
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hc : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_right (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hv
  have hr : ρ = ((2 * m + 1 : ℕ) : ℝ) * δ := by
    dsimp [ρ, δ]
    push_cast
    field_simp
  have hcR : (s.card : ℝ) * δ ^ Module.finrank ℝ E ≤ ρ ^ Module.finrank ℝ E := by
    simpa [ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hc
  rw [hr, mul_pow] at hcR
  have hcR' := (mul_le_mul_right (pow_pos hδ (Module.finrank ℝ E))).mp hcR
  exact_mod_cast hcR'

/-- A maximal separated subset gives a net without any dimension-dependent
loss in the resolution. All centers remain in the unit ball. -/
theorem exists_unit_ball_net {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (hm : 0 < m) :
    ∃ s : Finset E, (∀ y ∈ s, ‖y‖ ≤ 1) ∧
      s.card ≤ (2 * m + 1) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ < (m : ℝ)⁻¹ := by
  classical
  let P (s : Finset E) : Prop := (∀ x ∈ s, ‖x‖ ≤ 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (m : ℝ)⁻¹ ≤ ‖x - y‖
  let C : Set ℕ := {n | ∃ s : Finset E, P s ∧ s.card = n}
  have hC : C.Nonempty := ⟨0, ∅, by simp [P]⟩
  have hbound : BddAbove C := by
    refine ⟨(2 * m + 1) ^ Module.finrank ℝ E, ?_⟩
    rintro n ⟨s, hs, rfl⟩
    exact separated_unit_ball_card_le m hm s hs.1 hs.2
  obtain ⟨s, hs, hsc⟩ := Nat.sSup_mem hC hbound
  refine ⟨s, hs.1, separated_unit_ball_card_le m hm s hs.1 hs.2, ?_⟩
  intro x hx
  by_contra! hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hxs : x ∉ s := by
    intro h
    have := hn x h
    simp only [sub_self, norm_zero] at this
    exact (inv_pos.mpr hmR).not_le this
  have hP : P (insert x s) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact hx
      · exact hs.1 y hys
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with rfl | hys
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hyz rfl).elim
        · exact hn z hz
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · rw [norm_sub_rev]; exact hn y hys
        · exact hs.2 y hys z hz hyz
  have hc : (insert x s).card ≤ sSup C := le_csSup hbound ⟨insert x s, hP, rfl⟩
  rw [Finset.card_insert_of_not_mem hxs, ← hsc] at hc
  omega

end AmpLean
