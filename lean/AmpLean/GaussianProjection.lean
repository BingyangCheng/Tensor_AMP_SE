import AmpLean.GaussianAdaptive

/-!
Orthogonal residuals and Schur complements for successive Gaussian queries.
All matrices in this module are finite deterministic matrices. The identities
can subsequently be applied pointwise on measurable good-history events.
-/

namespace AmpLean

noncomputable def gaussianResidual {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) : Matrix D D ℝ := 1 - gaussianRegression A * A

section Projection
variable {D R S : Type*} [Fintype D] [Fintype R] [Fintype S]
    [DecidableEq D] [DecidableEq R] [DecidableEq S]

theorem gaussianResidual_transpose (A : Matrix R D ℝ) :
    (gaussianResidual A).transpose = gaussianResidual A := by
  unfold gaussianResidual gaussianRegression
  rw [Matrix.transpose_sub, Matrix.transpose_one, gaussian_regression_projection_symmetric]

theorem gaussianResidual_idempotent (A : Matrix R D ℝ) (hA : IsUnit (A * A.transpose)) :
    gaussianResidual A * gaussianResidual A = gaussianResidual A := by
  have hAH : A * gaussianRegression A = 1 := gaussian_regression_right_inverse A hA
  have hP : (gaussianRegression A * A) * (gaussianRegression A * A) =
      gaussianRegression A * A := by
    calc
      _ = gaussianRegression A * (A * gaussianRegression A) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAH, Matrix.mul_one]
  unfold gaussianResidual
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, hP, sub_self, sub_zero]

theorem gaussianResidual_annihilates (A : Matrix R D ℝ) (hA : IsUnit (A * A.transpose)) :
    A * gaussianResidual A = 0 := by
  have hAH : A * gaussianRegression A = 1 := gaussian_regression_right_inverse A hA
  simp only [gaussianResidual, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, hAH, Matrix.one_mul, sub_self]

theorem gaussianResidual_regression_zero (A : Matrix R D ℝ) (hA : IsUnit (A * A.transpose)) :
    gaussianResidual A * gaussianRegression A = 0 := by
  have hAH : A * gaussianRegression A = 1 := gaussian_regression_right_inverse A hA
  simp only [gaussianResidual, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, hAH, Matrix.mul_one, sub_self]

omit [Fintype S] [DecidableEq S] in
/-- The innovation is the new query restricted to the old orthogonal residual. -/
theorem gaussian_innovation_covariance (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (hA : IsUnit (A * A.transpose)) :
    (B * gaussianResidual A) * (B * gaussianResidual A).transpose =
      B * gaussianResidual A * B.transpose := by
  rw [Matrix.transpose_mul, gaussianResidual_transpose]
  calc
    _ = B * (gaussianResidual A * gaussianResidual A) * B.transpose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [gaussianResidual_idempotent A hA]

omit [Fintype S] [DecidableEq S] in
/-- The same covariance is exactly the Schur complement in the enlarged response Gram. -/
theorem gaussian_innovation_schur (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (hA : IsUnit (A * A.transpose)) :
    (B * gaussianResidual A) * (B * gaussianResidual A).transpose =
      B * B.transpose - (B * A.transpose) * (A * A.transpose)⁻¹ * (A * B.transpose) := by
  rw [gaussian_innovation_covariance A B hA]
  simp only [gaussianResidual, gaussianRegression, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]

omit [DecidableEq S] in
/-- Positivity of a block matrix implies positivity of its upper-left block. -/
theorem block_posDef_left (M : Matrix R R ℝ) (C : Matrix R S ℝ) (V : Matrix S S ℝ)
    (h : (Matrix.fromBlocks M C C.transpose V).PosDef) : M.PosDef := by
  let T : Matrix (R ⊕ S) R ℝ := Matrix.fromRows 1 0
  have hinj : Function.Injective T.mulVec := by
    intro x y hxy
    have he := congrArg (fun z : R ⊕ S → ℝ => fun i => z (Sum.inl i)) hxy
    simpa [T, Matrix.fromRows_mulVec] using he
  have hp := h.conjTranspose_mul_mul_same hinj
  simpa [T, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows,
    Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows] using hp

/-- A positive definite enlarged block Gram has a positive definite Schur complement. -/
theorem block_schur_posDef (M : Matrix R R ℝ) (C : Matrix R S ℝ) (V : Matrix S S ℝ)
    (h : (Matrix.fromBlocks M C C.transpose V).PosDef) :
    (V - C.transpose * M⁻¹ * C).PosDef := by
  have hM := block_posDef_left M C V h
  have hMC : M * (M⁻¹ * C) = C :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  let T : Matrix (R ⊕ S) S ℝ := Matrix.fromRows (-(M⁻¹ * C)) 1
  have hinj : Function.Injective T.mulVec := by
    intro x y hxy
    have he := congrArg (fun z : R ⊕ S → ℝ => fun i => z (Sum.inr i)) hxy
    simpa [T, Matrix.fromRows_mulVec] using he
  have hp := h.conjTranspose_mul_mul_same hinj
  simpa [T, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows,
    Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows,
    hMC, sub_eq_add_neg, add_comm] using hp

/-- Full stacked-response positivity supplies the innovation nondegeneracy;
no lower bound on the conditional residual factor itself is assumed. -/
theorem gaussian_innovation_posDef (A : Matrix R D ℝ) (B : Matrix S D ℝ)
    (h : (Matrix.fromRows A B * (Matrix.fromRows A B).transpose).PosDef) :
    ((B * gaussianResidual A) * (B * gaussianResidual A).transpose).PosDef := by
  have hcross : (A * B.transpose).transpose = B * A.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hb : (Matrix.fromBlocks (A * A.transpose) (A * B.transpose)
      (A * B.transpose).transpose (B * B.transpose)).PosDef := by
    simpa only [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hcross] using h
  have ha := (block_posDef_left _ _ _ hb).isUnit
  rw [gaussian_innovation_schur A B ha]
  simpa only [hcross] using block_schur_posDef _ _ _ hb

end Projection

end AmpLean
