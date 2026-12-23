import AmpLean.GaussianModel

/-! Principal PSD square roots on eigenvectors, including zero eigenvalues.
These identities will be applied to species-supported vectors in the actual
conditional-covariance comparison. No spectral lower bound is required. -/

namespace AmpLean
section PositiveSqrtRestriction
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem psd_sqrt_mulVec_zero (A : Matrix D D ℝ) (hA : A.PosSemidef)
    (z : D → ℝ) (hz : A.mulVec z = 0) : hA.sqrt.mulVec z = 0 := by
  apply dotProduct_self_eq_zero.mp
  have hs : hA.sqrt.transpose = hA.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef_sqrt.1
  calc
    _ = dotProduct z ((hA.sqrt.transpose * hA.sqrt).mulVec z) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = 0 := by rw [hs, hA.sqrt_mul_self, hz, dotProduct_zero]

theorem psd_sqrt_eigenvector (A : Matrix D D ℝ) (hA : A.PosSemidef)
    (c : ℝ) (hc : 0 ≤ c) (z : D → ℝ) (hz : A.mulVec z = c • z) :
    hA.sqrt.mulVec z = Real.sqrt c • z := by
  by_cases hc0 : c = 0
  · subst c
    simp only [zero_smul] at hz
    simpa using psd_sqrt_mulVec_zero A hA z hz
  have hp : 0 < Real.sqrt c := Real.sqrt_pos.2 (lt_of_le_of_ne hc (Ne.symm hc0))
  have hdiag : (Matrix.diagonal (fun _ : D => Real.sqrt c)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fun _ => hp)
  have hu := (Matrix.PosDef.posSemidef_add hA.posSemidef_sqrt hdiag).isUnit
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
  apply hinj
  simp only [Matrix.add_mulVec, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, hA.sqrt_mul_self, hz]
  have hd (v : D → ℝ) : (Matrix.diagonal (fun _ : D => Real.sqrt c)).mulVec v =
      Real.sqrt c • v := by ext i; simp
  rw [hd, hd, smul_add, smul_smul, Real.mul_self_sqrt hc]
  exact add_comm _ _

end PositiveSqrtRestriction
end AmpLean
