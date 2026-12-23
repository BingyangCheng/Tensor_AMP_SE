import AmpLean.GaussianConditioning

/-! A positive covariance lower bound controls the energy of its inverse.
The finite-source specialization uses the original D.3 Gram/amplitude bounds. -/

namespace AmpLean
set_option maxHeartbeats 800000

theorem matrix_inverse_energy_of_lower_bound {D : Type*} [Fintype D] [DecidableEq D]
    (M : Matrix D D ℝ) (a : ℝ) (ha : 0 < a) (hM : (M - a • 1).PosSemidef)
    (v : D → ℝ) :
    ∑ i, (M⁻¹.mulVec v i)^2 ≤ (a^2)⁻¹ * ∑ i, (v i)^2 := by
  have hu := (matrix_posDef_of_positive_lower_bound M a ha hM).isUnit
  let z := M⁻¹.mulVec v
  have hz : M.mulVec z = v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  have hL := hM.2 z
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, hz] at hL
  have hL' : a * (∑ i, (z i)^2) ≤ ∑ i, z i * v i := by
    simpa only [dotProduct, smul_eq_mul, ← pow_two] using sub_nonneg.mp hL
  have hZ : 0 ≤ ∑ i, (z i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : (a * ∑ i, (z i)^2)^2 ≤ (∑ i, z i * v i)^2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hZ) hL' 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z v
  have hbound : a^2 * (∑ i, (z i)^2) ≤ ∑ i, (v i)^2 := by
    by_cases hzero : (∑ i, (z i)^2) = 0
    · simpa only [hzero, mul_zero] using hV
    · have hpos : 0 < ∑ i, (z i)^2 := lt_of_le_of_ne hZ (Ne.symm hzero)
      have hm : (∑ i, (z i)^2) * (a^2 * ∑ i, (z i)^2) ≤
          (∑ i, (z i)^2) * ∑ i, (v i)^2 := by nlinarith [hs, hc]
      exact (mul_le_mul_left hpos).mp hm
  have hf := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (sq_nonneg a))
  have ha2 : a^2 ≠ 0 := pow_ne_zero _ ha.ne'
  simpa only [← mul_assoc, inv_mul_cancel₀ ha2, one_mul] using hf

theorem finiteSource_inverse_energy_bound {D R : Type*}
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype R] [DecidableEq R]
    {p : ℕ} (hp : 3 ≤ p) (F : Matrix D R ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) (v : R × D → ℝ) :
    ∑ i, ((finiteSourceResponseCovariance F γ)⁻¹.mulVec v i)^2 ≤
      (((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) /
        (max 1 (Real.sqrt b))^2)^2)⁻¹ * ∑ i, (v i)^2 := by
  apply matrix_inverse_energy_of_lower_bound
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  · exact (finiteSourceResponseCovariance_d3_operator_bounds hp F a b ha hab
      hFL hFU γ γmin γmax hmin hγ).1

end AmpLean
