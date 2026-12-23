import AmpLean.GaussianProjection

/-!
Appending a Gaussian query agrees exactly with conditioning on the enlarged
stack. This identifies both the regression mean and the orthogonal residual
factor; equality of covariance matrices alone is not used as a substitute.
-/

namespace AmpLean

section Stack
variable {D R S : Type*} [Fintype D] [Fintype R] [Fintype S]
    [DecidableEq D] [DecidableEq R] [DecidableEq S]

omit [DecidableEq D] in
/-- A right inverse with symmetric fitted projection is the canonical
Gaussian regression matrix. -/
theorem gaussianRegression_unique (A : Matrix R D ℝ) (H : Matrix D R ℝ)
    (hM : IsUnit (A * A.transpose)) (hAH : A * H = 1)
    (hP : (H * A).transpose = H * A) : H = gaussianRegression A := by
  have ht := congrArg Matrix.transpose hAH
  simp only [Matrix.transpose_mul, Matrix.transpose_one] at ht
  have he : H * (A * A.transpose) = A.transpose := by
    calc
      _ = (H * A) * A.transpose := by rw [Matrix.mul_assoc]
      _ = (H * A).transpose * A.transpose := by rw [hP]
      _ = A.transpose * (H.transpose * A.transpose) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A.transpose := by rw [ht, Matrix.mul_one]
  calc
    H = H * (A * A.transpose) * (A * A.transpose)⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)).symm
    _ = gaussianRegression A := by rw [he]; rfl

/-- The innovation regression lies in the old residual subspace. -/
theorem gaussianResidual_innovation_regression (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (hA : IsUnit (A * A.transpose)) :
    gaussianResidual A * gaussianRegression (B * gaussianResidual A) =
      gaussianRegression (B * gaussianResidual A) := by
  have he : gaussianResidual A * (B * gaussianResidual A).transpose =
      (B * gaussianResidual A).transpose := by
    rw [Matrix.transpose_mul, gaussianResidual_transpose]
    rw [← Matrix.mul_assoc, gaussianResidual_idempotent A hA]
  unfold gaussianRegression
  rw [← Matrix.mul_assoc, he]

/-- Algebraic fitted-projection formula for the incremental regression. -/
theorem gaussian_incremental_fitted_projection (A : Matrix R D ℝ) (B : Matrix S D ℝ) :
    Matrix.fromCols
      (gaussianRegression A - gaussianRegression (B * gaussianResidual A) * B * gaussianRegression A)
      (gaussianRegression (B * gaussianResidual A)) * Matrix.fromRows A B =
        gaussianRegression A * A +
          gaussianRegression (B * gaussianResidual A) * (B * gaussianResidual A) := by
  rw [Matrix.fromCols_mul_fromRows]
  simp only [gaussianResidual, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Appending a block of queries gives the usual incremental regression,
provided the enlarged response Gram is positive definite. -/
theorem gaussian_stacked_regression (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (h : (Matrix.fromRows A B * (Matrix.fromRows A B).transpose).PosDef) :
    gaussianRegression (Matrix.fromRows A B) = Matrix.fromCols
      (gaussianRegression A - gaussianRegression (B * gaussianResidual A) * B * gaussianRegression A)
      (gaussianRegression (B * gaussianResidual A)) := by
  have hb : (Matrix.fromBlocks (A * A.transpose) (A * B.transpose)
      (A * B.transpose).transpose (B * B.transpose)).PosDef := by
    simpa only [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hA := (block_posDef_left _ _ _ hb).isUnit
  have hC := (gaussian_innovation_posDef A B h).isUnit
  have hAH : A * gaussianRegression A = 1 := gaussian_regression_right_inverse A hA
  have hCH : (B * gaussianResidual A) * gaussianRegression (B * gaussianResidual A) = 1 :=
    gaussian_regression_right_inverse _ hC
  have hRH := gaussianResidual_innovation_regression A B hA
  have hBH : B * gaussianRegression (B * gaussianResidual A) = 1 := by
    rw [← hRH, ← Matrix.mul_assoc, hCH]
  have hAZ : A * gaussianRegression (B * gaussianResidual A) = 0 := by
    rw [← hRH, ← Matrix.mul_assoc, gaussianResidual_annihilates A hA, Matrix.zero_mul]
  apply (gaussianRegression_unique _ _ h.isUnit ?_ ?_).symm
  · rw [Matrix.fromRows_mul_fromCols]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAH, hBH, hAZ,
      Matrix.zero_mul, Matrix.one_mul, sub_zero, sub_self, Matrix.fromBlocks_one]
  · rw [gaussian_incremental_fitted_projection, Matrix.transpose_add]
    simp only [gaussianRegression, gaussian_regression_projection_symmetric]

/-- The recursive residual factor is exactly the orthogonal projector for the
enlarged stack, even though that residual factor is singular. -/
theorem gaussian_stacked_residual (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (h : (Matrix.fromRows A B * (Matrix.fromRows A B).transpose).PosDef) :
    gaussianUpdateFactor (gaussianResidual A) B = gaussianResidual (Matrix.fromRows A B) := by
  have hb : (Matrix.fromBlocks (A * A.transpose) (A * B.transpose)
      (A * B.transpose).transpose (B * B.transpose)).PosDef := by
    simpa only [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hRH := gaussianResidual_innovation_regression A B (block_posDef_left _ _ _ hb).isUnit
  change gaussianResidual A * (1 - gaussianRegression (B * gaussianResidual A) *
    (B * gaussianResidual A)) = 1 - gaussianRegression (Matrix.fromRows A B) * Matrix.fromRows A B
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hRH,
    gaussian_stacked_regression A B h, gaussian_incremental_fitted_projection]
  unfold gaussianResidual
  abel

/-- Updating the posterior mean with the new response equals regression on
all past and new responses at once. -/
theorem gaussian_stacked_mean (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (h : (Matrix.fromRows A B * (Matrix.fromRows A B).transpose).PosDef)
    (y : R → ℝ) (z : S → ℝ) :
    gaussianUpdateMean ((gaussianRegression A).mulVec y) (gaussianResidual A) B z =
      (gaussianRegression (Matrix.fromRows A B)).mulVec (Sum.elim y z) := by
  have hb : (Matrix.fromBlocks (A * A.transpose) (A * B.transpose)
      (A * B.transpose).transpose (B * B.transpose)).PosDef := by
    simpa only [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hRH := gaussianResidual_innovation_regression A B (block_posDef_left _ _ _ hb).isUnit
  rw [gaussianUpdateMean, hRH, gaussian_stacked_regression A B h,
    Matrix.fromCols_mulVec_sumElim]
  simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

end Stack

end AmpLean
