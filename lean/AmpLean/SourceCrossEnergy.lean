import AmpLean.SourceInnovationEnergy

/-! The new/past response block inherits a dimension-independent energy bound
from the enlarged response Gram. The finite-source bound uses D.3 directly. -/

namespace AmpLean
set_option maxHeartbeats 800000

theorem psd_matrix_vector_energy_upper {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (hA : A.PosSemidef) (C : ℝ) (hC : 0 ≤ C)
    (hU : (C • (1 : Matrix D D ℝ) - A).PosSemidef) (z : D → ℝ) :
    ∑ i, (A.mulVec z i)^2 ≤ C^2 * ∑ i, (z i)^2 := by
  have hu (v : D → ℝ) : dotProduct (hA.sqrt.mulVec v) (hA.sqrt.mulVec v) ≤
      C * dotProduct v v := by
    rw [psd_sqrt_vector_energy]
    have hx := hU.2 v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hx
    linarith
  have h := (hu (hA.sqrt.mulVec z)).trans (mul_le_mul_of_nonneg_left (hu z) hC)
  rw [Matrix.mulVec_mulVec, hA.sqrt_mul_self] at h
  simpa only [dotProduct, ← pow_two, ← mul_assoc] using h

theorem sourceNewCross_energy_upper {D R : Type*} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hU : (C • (1 : Matrix (Option R × D) (Option R × D) ℝ) -
      sourceResponseCovariance q γ).PosSemidef) (z : R × D → ℝ) :
    ∑ i, ((sourceNewCross q γ).transpose.mulVec z i)^2 ≤
      C^2 * ∑ ri, (z ri)^2 := by
  let v : Option R × D → ℝ := fun li => li.1.elim 0 (fun r => z (r,li.2))
  have he (i : D) : (sourceResponseCovariance q γ).mulVec v (none,i) =
      (sourceNewCross q γ).transpose.mulVec z i := by
    have hb (r : R) (j : D) : (sourceNewCross q γ).transpose i (r,j) =
        sourceResponseCovariance q γ (none,i) (some r,j) := by
      simp only [sourceNewCross, Matrix.transpose_mul, Matrix.transpose_transpose]
      rfl
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
      v, Option.elim, mul_zero, Finset.sum_const_zero, zero_add, hb]
  have hA : (sourceResponseCovariance q γ).PosSemidef := by
    simpa only [sourceResponseCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (sourceResponseMatrix q γ)
  have h := psd_matrix_vector_energy_upper _ hA C hC hU v
  have hv : (∑ li, (v li)^2) = ∑ ri, (z ri)^2 := by
    simp [v, Fintype.sum_prod_type, Fintype.sum_option]
  rw [hv] at h
  apply le_trans _ h
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem finiteSourceNewCross_energy_upper {D R : Type*}
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype R] [DecidableEq R]
    {p : ℕ} (hp : 3 ≤ p) (F : Matrix D (Option R) ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • 1).PosSemidef)
    (hFU : (b • (1 : Matrix (Option R) (Option R) ℝ) -
      (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax) (z : R × D → ℝ) :
    ∑ i, ((sourceNewCross (fun r i => normalizedQueryMatrix F i r) γ).transpose.mulVec z i)^2 ≤
      ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) /
        (min 1 (Real.sqrt a))^2)^2 * ∑ ri, (z ri)^2 := by
  apply sourceNewCross_energy_upper
  · positivity
  · simpa only [finiteSourceResponseCovariance, finiteSourceResponse_normalized] using
      (finiteSourceResponseCovariance_d3_operator_bounds hp F a b ha hab
        hFL hFU γ γmin γmax hmin hγ).2

end AmpLean
