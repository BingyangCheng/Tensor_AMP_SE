import AmpLean.GaussianModel

/-! Hilbert--Schmidt energy from rank and a Euclidean operator bound. -/

namespace AmpLean
section SymmetricRankEnergy
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem symmetric_frobenius_spectral (A : Matrix D D ℝ) (hA : A.IsHermitian) :
    (∑ i, ∑ j, (A i j)^2) = ∑ i, (hA.eigenvalues i)^2 := by
  let U : Matrix D D ℝ := hA.eigenvectorUnitary
  let E : Matrix D D ℝ := Matrix.diagonal hA.eigenvalues
  have he : A = U * E * star U := by simpa [U, E] using hA.spectral_theorem
  have hu : star U * U = 1 := by
    exact unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAA : A * A = U * (E * E) * star U := by
    calc
      A * A = (U * E * star U) * (U * E * star U) := by rw [← he]
      _ = U * E * (star U * U) * E * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  calc
    (∑ i, ∑ j, (A i j)^2) = (A * A).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hs : A j i = A i j := by simpa only [star_trivial] using hA.apply i j
      rw [hs, pow_two]
    _ = (E * E).trace := by rw [hAA, Matrix.trace_mul_cycle, hu, Matrix.one_mul]
    _ = _ := by simp [E, Matrix.diagonal_mul_diagonal, Matrix.trace, pow_two]

theorem symmetric_eigenvalue_energy_bound (A : Matrix D D ℝ) (hA : A.IsHermitian)
    (C : ℝ) (hC : ∀ z : D → ℝ,
      dotProduct (A.mulVec z) (A.mulVec z) ≤ C * dotProduct z z) (i : D) :
    (hA.eigenvalues i)^2 ≤ C := by
  let v : D → ℝ := hA.eigenvectorBasis i
  have hv : dotProduct v v = 1 := by
    have h := hA.eigenvectorBasis.orthonormal.norm_eq_one i
    have hinner := real_inner_self_eq_norm_sq (hA.eigenvectorBasis i)
    rw [h] at hinner
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, one_pow] using hinner
  have he : A.mulVec v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have h := hC v
  rw [he, smul_dotProduct, dotProduct_smul, hv] at h
  simpa [pow_two, mul_assoc] using h

theorem symmetric_frobenius_le_rank (A : Matrix D D ℝ) (hA : A.IsHermitian)
    (C : ℝ) (hC : ∀ z : D → ℝ,
      dotProduct (A.mulVec z) (A.mulVec z) ≤ C * dotProduct z z) :
    (∑ i, ∑ j, (A i j)^2) ≤ (A.rank : ℝ) * C := by
  rw [symmetric_frobenius_spectral, hA.rank_eq_card_non_zero_eigs]
  have hs : (∑ i : D, (hA.eigenvalues i)^2) =
      ∑ i : {i : D // hA.eigenvalues i ≠ 0}, (hA.eigenvalues i)^2 := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun i : D => hA.eigenvalues i ≠ 0)
      (fun i => (hA.eigenvalues i)^2)
    have hz : (∑ i : {i : D // ¬ hA.eigenvalues i ≠ 0}, (hA.eigenvalues i)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [not_not.mp i.property]
    simpa only [hz, add_zero] using h.symm
  rw [hs]
  calc
    _ ≤ ∑ _ : {i : D // hA.eigenvalues i ≠ 0}, C :=
      Finset.sum_le_sum (fun i _ => symmetric_eigenvalue_energy_bound A hA C hC i)
    _ = _ := by simp

end SymmetricRankEnergy
end AmpLean
