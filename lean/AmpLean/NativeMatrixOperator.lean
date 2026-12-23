import AmpLean.NativeRowDerivative

/-! Euclidean row multiplication, with both operator/Frobenius comparisons.
For a symmetric PSD matrix its Euclidean operator norm is the spectral
covariance norm used in the manuscript. -/

namespace AmpLean
set_option maxHeartbeats 2000000

theorem normalizedFrobenius_unit_row {P : Type*} [Fintype P]
    (x : EuclideanSpace ℝ P) :
    normalizedFrobenius (fun (_ : Unit) p => x p) = ‖x‖ := by
  have hs : ‖matrixEuclidean (fun (_ : Unit) p => x p)‖^2 = ‖x‖^2 := by
    rw [matrixEuclidean_norm_sq]
    simp only [Finset.univ_unique, Finset.sum_singleton,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,sq_abs]
  have hn : ‖matrixEuclidean (fun (_ : Unit) p => x p)‖ = ‖x‖ := by
    nlinarith [norm_nonneg (matrixEuclidean (fun (_ : Unit) p => x p)),norm_nonneg x]
  simp [normalizedFrobenius,hn]

section Operator
variable {P Q : Type*} [Fintype P] [Fintype Q]

noncomputable def nativeMatrixOperator (S : EuclideanSpace ℝ (P × Q)) :
    EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q :=
  ∑ a, (EuclideanSpace.proj a).smulRight (nativeRow (fun a b => S (a,b)) a)

theorem nativeMatrixOperator_apply (S : EuclideanSpace ℝ (P × Q))
    (x : EuclideanSpace ℝ P) (b : Q) :
    nativeMatrixOperator S x b = ∑ a, x a*S (a,b) := by
  change (EuclideanSpace.proj b) (nativeMatrixOperator S x) = _
  simp [nativeMatrixOperator,map_sum,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,nativeRow]

theorem nativeMatrixOperator_norm_bound (S : EuclideanSpace ℝ (P × Q)) :
    ‖nativeMatrixOperator S‖ ≤ ‖S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (nativeMatrixOperator S) (norm_nonneg S)
  intro x
  have hb := normalizedFrobenius_right_multiply (fun (_ : Unit) a => x a) S
  have he : nativeRightMultiply (fun (_ : Unit) a => x a) S =
      fun (_ : Unit) b => nativeMatrixOperator S x b := by
    funext i b
    exact (nativeMatrixOperator_apply S x b).symm
  rw [he,normalizedFrobenius_unit_row,normalizedFrobenius_unit_row] at hb
  simpa only [mul_comm] using hb

theorem nativeMatrixOperator_derivative [DecidableEq P]
    (L : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    nativeMatrixOperator (nativeDerivativeMatrix L) = L := by
  ext x b
  rw [nativeMatrixOperator_apply]
  exact (nativeDerivativeMatrix_row_action L x b).symm

theorem nativeDerivativeMatrix_operator_le [DecidableEq P]
    (L : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    ‖L‖ ≤ ‖nativeDerivativeMatrix L‖ := by
  have h := nativeMatrixOperator_norm_bound (nativeDerivativeMatrix L)
  rw [nativeMatrixOperator_derivative] at h
  exact h

theorem nativeDerivativeMatrix_operator_difference [DecidableEq P]
    (L K : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ Q) :
    ‖L-K‖ ≤ ‖nativeDerivativeMatrix L-nativeDerivativeMatrix K‖ := by
  rw [← nativeDerivativeMatrix_sub]
  exact nativeDerivativeMatrix_operator_le _

end Operator
end AmpLean
