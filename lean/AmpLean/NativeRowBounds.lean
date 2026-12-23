import AmpLean.NativeMatrixOverlaps

/-! Dimension-uniform row-array bounds in the native normalized Frobenius
norm. These bounds apply pointwise and do not presume path tightness. -/

namespace AmpLean
set_option maxHeartbeats 2200000

noncomputable def nativeRow {I P : Type*} [Fintype P] (X : I → P → ℝ) (i : I) :
    EuclideanSpace ℝ P := (WithLp.equiv 2 (P → ℝ)).symm (X i)

theorem matrixEuclidean_row_energy {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : ‖matrixEuclidean X‖^2 = ∑ i, ‖nativeRow X i‖^2 := by
  rw [matrixEuclidean_norm_sq]
  simp only [PiLp.norm_sq_eq_of_L2,
    nativeRow, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]

theorem normalizedFrobenius_triangle {I P : Type*} [Fintype I] [Fintype P]
    (X Y : I → P → ℝ) :
    normalizedFrobenius (X+Y) ≤ normalizedFrobenius X + normalizedFrobenius Y := by
  have he : matrixEuclidean (X+Y) = matrixEuclidean X + matrixEuclidean Y := rfl
  dsimp only [normalizedFrobenius]
  rw [he, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem normalizedFrobenius_neg {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : normalizedFrobenius (-X) = normalizedFrobenius X := by
  change (Real.sqrt (Fintype.card I : ℝ))⁻¹ * ‖-matrixEuclidean X‖ = _
  rw [norm_neg]
  rfl

noncomputable def nativeRightMultiply {I P Q : Type*} [Fintype P]
    (X : I → P → ℝ) (S : EuclideanSpace ℝ (P × Q)) : I → Q → ℝ :=
  fun i b => ∑ a, X i a * S (a,b)

theorem normalizedFrobenius_right_multiply {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (S : EuclideanSpace ℝ (P × Q)) :
    normalizedFrobenius (nativeRightMultiply X S) ≤ normalizedFrobenius X * ‖S‖ := by
  have hx : ‖matrixEuclidean (fun a i => X i a)‖ = ‖matrixEuclidean X‖ := by
    have he : ‖matrixEuclidean (fun a i => X i a)‖^2 = ‖matrixEuclidean X‖^2 := by
      rw [matrixEuclidean_norm_sq, matrixEuclidean_norm_sq]
      exact Finset.sum_comm
    nlinarith [norm_nonneg (matrixEuclidean (fun a i => X i a)), norm_nonneg (matrixEuclidean X)]
  have hs : matrixEuclidean (fun a b => S (a,b)) = S := by ext ab; rfl
  have h := nativeCrossGram_norm_bound (fun a i => X i a) (fun a b => S (a,b))
  rw [hx, hs] at h
  change ‖matrixEuclidean (nativeRightMultiply X S)‖ ≤ ‖matrixEuclidean X‖*‖S‖ at h
  dsimp only [normalizedFrobenius]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem nativeRightMultiply_sub {I P Q : Type*} [Fintype P]
    (X Y : I → P → ℝ) (S T : EuclideanSpace ℝ (P × Q)) :
    nativeRightMultiply X S - nativeRightMultiply Y T =
      nativeRightMultiply (X-Y) S + nativeRightMultiply Y (S-T) := by
  funext i b
  simp only [nativeRightMultiply, Pi.sub_apply, Pi.add_apply, PiLp.sub_apply,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

theorem normalizedFrobenius_right_difference {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X Y : I → P → ℝ) (S T : EuclideanSpace ℝ (P × Q)) :
    normalizedFrobenius (nativeRightMultiply X S - nativeRightMultiply Y T) ≤
      normalizedFrobenius (X-Y)*‖S‖ + normalizedFrobenius Y*‖S-T‖ := by
  rw [nativeRightMultiply_sub]
  exact (normalizedFrobenius_triangle _ _).trans (add_le_add
    (normalizedFrobenius_right_multiply (X-Y) S) (normalizedFrobenius_right_multiply Y (S-T)))

theorem normalizedFrobenius_row_growth {I P Q : Type*}
    [Fintype I] [Nonempty I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ i, ‖nativeRow Y i‖ ≤ L*(1+‖nativeRow X i‖)) :
    normalizedFrobenius Y ≤ 2*L*(1+normalizedFrobenius X) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsq : (normalizedFrobenius Y)^2 ≤ 2*L^2*(1+(normalizedFrobenius X)^2) := by
    have hs : (∑ i, ‖nativeRow Y i‖^2) ≤
        ∑ i, 2*L^2*(1+‖nativeRow X i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (by positivity))).mpr (hrow i)
      have hx := sq_nonneg (‖nativeRow X i‖-1)
      nlinarith [mul_nonneg (sq_nonneg L) hx]
    have h := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card I) :
      (0 : ℝ) ≤ Fintype.card I))
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h
    rw [← matrixEuclidean_row_energy, ← matrixEuclidean_row_energy] at h
    have hx : (normalizedFrobenius X)^2 = (Fintype.card I : ℝ)⁻¹ * ‖matrixEuclidean X‖^2 := by
      rw [normalizedFrobenius, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hy : (normalizedFrobenius Y)^2 = (Fintype.card I : ℝ)⁻¹ * ‖matrixEuclidean Y‖^2 := by
      rw [normalizedFrobenius, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hx,hy]
    convert h using 1
    field_simp
  have hx := normalizedFrobenius_nonneg X
  have hy := normalizedFrobenius_nonneg Y
  have htarget : 0 ≤ 2*L*(1+normalizedFrobenius X) := by positivity
  have hprod := mul_nonneg (sq_nonneg L) hx
  nlinarith [sq_nonneg (L*normalizedFrobenius X), sq_nonneg L]

end AmpLean
