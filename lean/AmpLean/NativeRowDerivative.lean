import AmpLean.NativeRowAverages

/-! The matrix of a genuine field derivative in the manuscript's row
convention: the input coordinate indexes the first matrix coordinate. -/

namespace AmpLean
set_option maxHeartbeats 1800000

section Derivative
variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q]

noncomputable def nativeDerivativeMatrix
    (L : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    EuclideanSpace ℝ (P × Q) :=
  matrixEuclidean (fun a b => L (EuclideanSpace.single a 1) b)

theorem nativeDerivativeMatrix_apply
    (L : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) (a : P) (b : Q) :
    nativeDerivativeMatrix L (a,b) = L (EuclideanSpace.single a 1) b := rfl

theorem nativeDerivativeMatrix_sub
    (L K : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    nativeDerivativeMatrix (L-K) = nativeDerivativeMatrix L - nativeDerivativeMatrix K := by
  ext ab
  rfl

theorem nativeDerivativeMatrix_row_action
    (L : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q)
    (x : EuclideanSpace ℝ P) (b : Q) :
    (L x) b = ∑ a, x a * nativeDerivativeMatrix L (a,b) := by
  have hx : (∑ a, x a • EuclideanSpace.single a 1) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun P ℝ).sum_repr x
  have h := congrArg (fun y => (EuclideanSpace.proj b) (L y)) hx
  simpa only [map_sum, map_smul, smul_eq_mul, nativeDerivativeMatrix_apply] using h.symm

theorem nativeDerivativeMatrix_norm_bound
    (L : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    ‖nativeDerivativeMatrix L‖ ≤ Real.sqrt (Fintype.card P : ℝ) * ‖L‖ := by
  have he : ‖nativeDerivativeMatrix L‖^2 =
      ∑ a, ‖L (EuclideanSpace.single a 1)‖^2 := by
    rw [nativeDerivativeMatrix, matrixEuclidean_row_energy]
    congr 1
  have hs : ‖nativeDerivativeMatrix L‖^2 ≤ (Fintype.card P : ℝ)*‖L‖^2 := by
    rw [he]
    calc
      _ ≤ ∑ _a : P, ‖L‖^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have h := L.le_opNorm (EuclideanSpace.single a 1)
        simp only [EuclideanSpace.norm_single, norm_one, mul_one] at h
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
      _ = _ := by simp
  have ht : (Real.sqrt (Fintype.card P : ℝ)*‖L‖)^2 =
      (Fintype.card P : ℝ)*‖L‖^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp : 0 ≤ Real.sqrt (Fintype.card P : ℝ)*‖L‖ := by positivity
  nlinarith [norm_nonneg (nativeDerivativeMatrix L)]

theorem nativeDerivativeMatrix_difference_bound
    (L K : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    ‖nativeDerivativeMatrix L-nativeDerivativeMatrix K‖ ≤
      Real.sqrt (Fintype.card P : ℝ)*‖L-K‖ := by
  rw [← nativeDerivativeMatrix_sub]
  exact nativeDerivativeMatrix_norm_bound _

end Derivative

end AmpLean
