import AmpLean.GaussianProjection

/-! Relabeling the observed coordinates changes neither the fitted Gaussian
vector nor its residual projection. These identities also cover empty stacks
and singular matrices; positivity is only needed later for conditioning. -/

namespace AmpLean

section Reindex
variable {D R S : Type*} [Fintype D] [Fintype R] [Fintype S]
  [DecidableEq D] [DecidableEq R] [DecidableEq S]

omit [DecidableEq D] in
theorem gaussianRegression_reindex (A : Matrix R D ℝ) (e : S ≃ R) :
    gaussianRegression (A.submatrix e id) = (gaussianRegression A).submatrix id e := by
  have hGram : A.submatrix e id * (A.submatrix e id).transpose =
      (A * A.transpose).submatrix e e := by
    rw [Matrix.transpose_submatrix]
    exact (Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id).symm
  rw [gaussianRegression, hGram, Matrix.inv_submatrix_equiv, Matrix.transpose_submatrix]
  exact (Matrix.submatrix_mul _ _ _ _ _ e.bijective).symm

omit [DecidableEq D] in
theorem gaussianRegression_reindex_mulVec (A : Matrix R D ℝ) (e : S ≃ R) (y : R → ℝ) :
    (gaussianRegression (A.submatrix e id)).mulVec (y ∘ e) =
      (gaussianRegression A).mulVec y := by
  rw [gaussianRegression_reindex, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_def, Equiv.apply_symm_apply]
  rfl

theorem gaussianResidual_reindex (A : Matrix R D ℝ) (e : S ≃ R) :
    gaussianResidual (A.submatrix e id) = gaussianResidual A := by
  rw [gaussianResidual, gaussianRegression_reindex,
    ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, Matrix.submatrix_id_id]
  rfl

end Reindex
end AmpLean
