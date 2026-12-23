import Mathlib

/-! Normalized Frobenius norms and actual cross-time matrix overlaps.
The row count may vary and the two channel sets may differ. -/

namespace AmpLean
set_option maxHeartbeats 2400000
open scoped Matrix

noncomputable def matrixEuclidean {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : EuclideanSpace ℝ (I × P) :=
  (WithLp.equiv 2 ((I × P) → ℝ)).symm (fun ip => X ip.1 ip.2)

noncomputable def normalizedFrobenius {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card I : ℝ))⁻¹ * ‖matrixEuclidean X‖

noncomputable def nativeCrossGram {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) : EuclideanSpace ℝ (P × Q) :=
  (WithLp.equiv 2 ((P × Q) → ℝ)).symm (fun pq => ∑ i, X i pq.1 * Y i pq.2)

noncomputable def nativeOverlap {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) : EuclideanSpace ℝ (P × Q) :=
  (Fintype.card I : ℝ)⁻¹ • nativeCrossGram X Y

theorem matrixEuclidean_norm_sq {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : ‖matrixEuclidean X‖^2 = ∑ i, ∑ a, (X i a)^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, matrixEuclidean,
    WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]

theorem normalizedFrobenius_nonneg {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : 0 ≤ normalizedFrobenius X :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)

theorem normalizedFrobenius_sq {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) :
    (normalizedFrobenius X)^2 = (Fintype.card I : ℝ)⁻¹ * ∑ i, ∑ a, (X i a)^2 := by
  rw [normalizedFrobenius, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), matrixEuclidean_norm_sq]

theorem nativeCrossGram_norm_bound {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) :
    ‖nativeCrossGram X Y‖ ≤ ‖matrixEuclidean X‖ * ‖matrixEuclidean Y‖ := by
  have hsq : ‖nativeCrossGram X Y‖^2 ≤
      ‖matrixEuclidean X‖^2 * ‖matrixEuclidean Y‖^2 := by
    calc
      _ = ∑ a, ∑ b, (∑ i, X i a * Y i b)^2 := by
        simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, nativeCrossGram,
          WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ a, ∑ b, (∑ i, (X i a)^2) * ∑ j, (Y j b)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = _ := by
        rw [matrixEuclidean_norm_sq, matrixEuclidean_norm_sq]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1 <;> apply Finset.sum_comm
  nlinarith [norm_nonneg (nativeCrossGram X Y),
    mul_nonneg (norm_nonneg (matrixEuclidean X)) (norm_nonneg (matrixEuclidean Y))]

theorem nativeOverlap_apply {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) (a : P) (b : Q) :
    nativeOverlap X Y (a,b) = (Fintype.card I : ℝ)⁻¹ * ∑ i, X i a * Y i b := rfl

theorem nativeOverlap_norm_bound {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) :
    ‖nativeOverlap X Y‖ ≤ normalizedFrobenius X * normalizedFrobenius Y := by
  have hc : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    _ = (Fintype.card I : ℝ)⁻¹ * ‖nativeCrossGram X Y‖ := by
      rw [nativeOverlap, norm_smul, Real.norm_of_nonneg hc]
    _ ≤ (Fintype.card I : ℝ)⁻¹ * (‖matrixEuclidean X‖ * ‖matrixEuclidean Y‖) :=
      mul_le_mul_of_nonneg_left (nativeCrossGram_norm_bound X Y) hc
    _ = _ := by
      have hs : (Real.sqrt (Fintype.card I : ℝ))⁻¹ ^ 2 = (Fintype.card I : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [normalizedFrobenius]
      rw [← hs]
      ring

theorem nativeOverlap_sub {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X X' : I → P → ℝ) (Y Y' : I → Q → ℝ) :
    nativeOverlap X Y - nativeOverlap X' Y' =
      nativeOverlap (X-X') Y + nativeOverlap X' (Y-Y') := by
  ext ab
  rcases ab with ⟨a,b⟩
  simp only [PiLp.sub_apply, PiLp.add_apply, nativeOverlap_apply,
    Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

theorem nativeOverlap_difference_bound {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X X' : I → P → ℝ) (Y Y' : I → Q → ℝ) :
    ‖nativeOverlap X Y - nativeOverlap X' Y'‖ ≤
      normalizedFrobenius (X-X') * normalizedFrobenius Y +
      normalizedFrobenius X' * normalizedFrobenius (Y-Y') := by
  rw [nativeOverlap_sub]
  exact (norm_add_le _ _).trans (add_le_add
    (nativeOverlap_norm_bound (X-X') Y) (nativeOverlap_norm_bound X' (Y-Y')))

theorem nativeOverlap_self_posSemidef {I P : Type*} [Fintype I] [Fintype P]
    (X : Matrix I P ℝ) : Matrix.PosSemidef (fun a b => nativeOverlap X X (a,b)) := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (R := ℝ) (X : Matrix I P ℝ)
  have hc : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have he : (fun a b => nativeOverlap X X (a,b)) =
      (Fintype.card I : ℝ)⁻¹ • ((Matrix.conjTranspose X) * X) := by
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, nativeOverlap_apply]
  rw [he]
  refine ⟨?_,fun x => ?_⟩
  · change Matrix.conjTranspose _ = _
    rw [Matrix.conjTranspose_smul, h.1]
    simp
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (h.2 x)

end AmpLean
