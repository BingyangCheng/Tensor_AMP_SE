import AmpLean.NativeRowBounds

/-! Empirical row averages, including average denoiser Jacobians. The
estimates convert rowwise bounds to normalized Frobenius bounds without
independence, high moments, or a uniform bound on individual field rows. -/

namespace AmpLean
set_option maxHeartbeats 1600000

noncomputable def nativeRowAverage {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) : EuclideanSpace ℝ P :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, nativeRow X i

theorem nativeRowAverage_apply {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) (a : P) :
    nativeRowAverage X a = (Fintype.card I : ℝ)⁻¹ * ∑ i, X i a := by
  change (EuclideanSpace.proj a) ((Fintype.card I : ℝ)⁻¹ • ∑ i, nativeRow X i) = _
  simp only [map_smul, map_sum]
  rfl

theorem nativeRowAverage_norm_le_average_norm {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) :
    ‖nativeRowAverage X‖ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖nativeRow X i‖ := by
  rw [nativeRowAverage, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem average_nativeRow_norm_bound {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]
    (X : I → P → ℝ) :
    (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖nativeRow X i‖ ≤ normalizedFrobenius X := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (∑ i, ‖nativeRow X i‖)^2 ≤ (Fintype.card I : ℝ) * ‖matrixEuclidean X‖^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← matrixEuclidean_row_energy] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (fun i => ‖nativeRow X i‖)
  have hs : ((Fintype.card I : ℝ)⁻¹ * ∑ i, ‖nativeRow X i‖)^2 ≤ (normalizedFrobenius X)^2 := by
    calc
      _ = (Fintype.card I : ℝ)⁻¹ ^ 2 * (∑ i, ‖nativeRow X i‖)^2 := mul_pow _ _ _
      _ ≤ (Fintype.card I : ℝ)⁻¹ ^ 2 * ((Fintype.card I : ℝ) * ‖matrixEuclidean X‖^2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by
        simp only [normalizedFrobenius, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
        ring
  have h0 : 0 ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖nativeRow X i‖ := by positivity
  nlinarith [normalizedFrobenius_nonneg X]

theorem nativeRowAverage_norm_bound {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]
    (X : I → P → ℝ) : ‖nativeRowAverage X‖ ≤ normalizedFrobenius X :=
  (nativeRowAverage_norm_le_average_norm X).trans (average_nativeRow_norm_bound X)

theorem nativeRowAverage_uniform_bound {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]
    (X : I → P → ℝ) (L : ℝ) (hX : ∀ i, ‖nativeRow X i‖ ≤ L) :
    ‖nativeRowAverage X‖ ≤ L := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (nativeRowAverage_norm_le_average_norm X).trans
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, L :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hX i))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = L := by simp [← mul_assoc, hc]

theorem nativeRowAverage_local_bound {I P Q : Type*}
    [Fintype I] [Nonempty I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) (L δ : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ i, ‖nativeRow Y i‖ ≤ L*(‖nativeRow X i‖+δ)) :
    ‖nativeRowAverage Y‖ ≤ L*(normalizedFrobenius X+δ) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖nativeRow Y i‖ := nativeRowAverage_norm_le_average_norm Y
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, L*(‖nativeRow X i‖+δ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hrow i))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = L*((Fintype.card I : ℝ)⁻¹*(∑ i, ‖nativeRow X i‖)+δ) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
      exact Or.inl (mul_comm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (average_nativeRow_norm_bound X) δ) hL

end AmpLean
