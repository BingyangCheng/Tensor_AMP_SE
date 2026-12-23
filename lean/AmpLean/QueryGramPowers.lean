import AmpLean.GramCoercivity

/-! Bounds for positive integer Hadamard powers of the actual query Gram.
These bounds concern entrywise powers, not matrix powers. -/

namespace AmpLean
section QueryGramPowers
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq R]

noncomputable def queryGramPower (q : R → D → ℝ) (k : ℕ) : Matrix R R ℝ :=
  fun r s => (coordInner (q r) (q s))^k

omit [DecidableEq R] in
theorem queryGramPower_succ_quadratic (q : R → D → ℝ) (k : ℕ) (z : R → ℝ) :
    coordInner z ((queryGramPower q (k+1)).mulVec z) =
      ∑ i : D, coordInner (fun r => q r i * z r)
        ((queryGramPower q k).mulVec (fun r => q r i * z r)) := by
  have h (r s : R) : queryGramPower q (k+1) r s =
      ∑ i : D, q r i * q s i * queryGramPower q k r s := by
    simp only [queryGramPower, pow_succ]
    change (coordInner (q r) (q s))^k * (∑ i : D, q r i * q s i) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp only [coordInner, Matrix.mulVec, dotProduct, h, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ r : R, ∑ i : D, ∑ s : R,
        z r * (q r i * q s i * queryGramPower q k r s * z s) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      ring

theorem queryGram_diagonal_bounds (q : R → D → ℝ) (a b : ℝ)
    (hQ : ∀ z : R → ℝ,
      a * coordInner z z ≤ coordInner z ((queryGramPower q 1).mulVec z) ∧
      coordInner z ((queryGramPower q 1).mulVec z) ≤ b * coordInner z z) (r : R) :
    a ≤ coordInner (q r) (q r) ∧ coordInner (q r) (q r) ≤ b := by
  simpa [coordInner, Matrix.mulVec, dotProduct, queryGramPower, Pi.single_apply]
    using hQ (Pi.single r 1)

theorem queryGramPower_bounds (q : R → D → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : ∀ z : R → ℝ,
      a * coordInner z z ≤ coordInner z ((queryGramPower q 1).mulVec z) ∧
      coordInner z ((queryGramPower q 1).mulVec z) ≤ b * coordInner z z) :
    ∀ k : ℕ, 1 ≤ k → ∀ z : R → ℝ,
      a^k * coordInner z z ≤ coordInner z ((queryGramPower q k).mulVec z) ∧
      coordInner z ((queryGramPower q k).mulVec z) ≤ b^k * coordInner z z := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using hQ
  | succ k hk ih =>
    intro z
    have hdiag : a * coordInner z z ≤
        (∑ i : D, coordInner (fun r => q r i * z r) (fun r => q r i * z r)) ∧
        (∑ i : D, coordInner (fun r => q r i * z r) (fun r => q r i * z r)) ≤
        b * coordInner z z := by
      have he : (∑ i : D, coordInner (fun r => q r i * z r) (fun r => q r i * z r)) =
          ∑ r : R, coordInner (q r) (q r) * (z r * z r) := by
        simp only [coordInner, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he]
      simp only [coordInner, Finset.mul_sum]
      constructor <;> apply Finset.sum_le_sum <;> intro r hr
      · exact mul_le_mul_of_nonneg_right (queryGram_diagonal_bounds q a b hQ r).1
          (mul_self_nonneg (z r))
      · exact mul_le_mul_of_nonneg_right (queryGram_diagonal_bounds q a b hQ r).2
          (mul_self_nonneg (z r))
    have hstep : a^k * (∑ i : D, coordInner (fun r => q r i * z r) (fun r => q r i * z r)) ≤
        coordInner z ((queryGramPower q (k+1)).mulVec z) ∧
        coordInner z ((queryGramPower q (k+1)).mulVec z) ≤
        b^k * (∑ i : D, coordInner (fun r => q r i * z r) (fun r => q r i * z r)) := by
      rw [queryGramPower_succ_quadratic]
      simp only [Finset.mul_sum]
      constructor <;> apply Finset.sum_le_sum <;> intro i hi
      · exact (ih _).1
      · exact (ih _).2
    constructor
    · calc
        _ = a^k * (a * coordInner z z) := by rw [pow_succ]; ring
        _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left hdiag.1 (pow_nonneg ha _)) hstep.1
    · calc
        _ ≤ _ := le_trans hstep.2 (mul_le_mul_of_nonneg_left hdiag.2 (pow_nonneg hb _))
        _ = _ := by rw [pow_succ]; ring

end QueryGramPowers
end AmpLean
