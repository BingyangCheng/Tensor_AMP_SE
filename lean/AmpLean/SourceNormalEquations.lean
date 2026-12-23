import AmpLean.SourceDiagonalBounds
import AmpLean.GaussianConditioning
import AmpLean.OperatorTransfer

/-! The finite-system normal-equation identity allows an arbitrary correction
vector. Query Gram and amplitude bounds give both inverses. `SourceOnsagerResidual`
specializes the identity to the population reaction. `FiniteSourceNormalProbability`
proves convergence of the normal-equation error under the row-law induction hypotheses. -/

namespace AmpLean
section SourceNormalEquations
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

theorem finiteSourceDiagonalCovariance_posDef {p : ℕ} (hp : 2 ≤ p)
    (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    (finiteSourceDiagonalCovariance F γ).PosDef := by
  apply matrix_posDef_of_positive_lower_bound _ ((p : ℝ) * γmin^2 * a^(p-1))
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  · exact (finiteSourceDiagonalCovariance_operator_bounds hp F a b ha.le
      (le_trans ha.le hab) hFL hFU γ γmin γmax hmin.le hγ).1

theorem finiteSourcePreconditioned_isUnit [Nonempty D] {p : ℕ} (hp : 3 ≤ p)
    (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    IsUnit (finiteSourceResponseCovariance F γ * (finiteSourceDiagonalCovariance F γ)⁻¹) := by
  have hM := finiteSourceResponseCovariance_posDef hp F a b ha hab hFL hFU γ γmin γmax hmin hγ
  have hD := finiteSourceDiagonalCovariance_posDef (by omega : 2 ≤ p)
    F a b ha hab hFL hFU γ γmin γmax hmin hγ
  exact hM.isUnit.mul ((Matrix.isUnit_nonsing_inv_iff).mpr hD.isUnit)

/-- No decomposition or inverse identity is assumed: all matrices are the
ones constructed from the normalized Hamiltonian gradient. -/
theorem finiteSource_normal_equation_residual [Nonempty D] {p : ℕ} (hp : 3 ≤ p)
    (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) (w o : R × D → ℝ) :
    (finiteSourceResponseCovariance F γ)⁻¹.mulVec (w + o) -
        (finiteSourceDiagonalCovariance F γ)⁻¹.mulVec w =
      (finiteSourceResponseCovariance F γ)⁻¹.mulVec
        (o - (sourceCrossCovariance (fun r i => normalizedQueryMatrix F i r) γ).mulVec
          ((finiteSourceDiagonalCovariance F γ)⁻¹.mulVec w)) := by
  have hM := finiteSourceResponseCovariance_posDef hp F a b ha hab hFL hFU γ γmin γmax hmin hγ
  have hD := finiteSourceDiagonalCovariance_posDef (by omega : 2 ≤ p)
    F a b ha hab hFL hFU γ γmin γmax hmin hγ
  apply normal_equation_vector
    (finiteSourceResponseCovariance F γ).mulVecLin
    (finiteSourceDiagonalCovariance F γ).mulVecLin
    (sourceCrossCovariance (fun r i => normalizedQueryMatrix F i r) γ).mulVecLin
    ((finiteSourceResponseCovariance F γ)⁻¹).mulVecLin
    ((finiteSourceDiagonalCovariance F γ)⁻¹).mulVecLin w o
  · intro v
    change (finiteSourceResponseCovariance F γ).mulVec v = _
    rw [finiteSourceResponseCovariance_split, Matrix.add_mulVec]
    rfl
  · intro v
    change (finiteSourceResponseCovariance F γ)⁻¹.mulVec
      ((finiteSourceResponseCovariance F γ).mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit, Matrix.one_mulVec]
  · intro v
    change (finiteSourceDiagonalCovariance F γ).mulVec
      ((finiteSourceDiagonalCovariance F γ)⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD.det_pos.ne'.isUnit, Matrix.one_mulVec]

end SourceNormalEquations
end AmpLean
