import AmpLean.GaussianNoiseExtension

/-! Normalized sums over disjoint finite Gaussian coordinate orbits.
Disjointness and the orbit size prove the projection identity B Bᵀ = I;
no covariance or Gaussian-law assumption is made about the projected vector. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section OrbitProjection
variable {D R A : Type*} [Fintype D] [Fintype R] [Fintype A]
    [DecidableEq D] [DecidableEq R]

noncomputable def gaussianOrbitMatrix (e : R × A → D) : Matrix R D ℝ :=
  fun r d => (Real.sqrt (Fintype.card A : ℝ))⁻¹ *
    ∑ a, if e (r,a) = d then 1 else 0

omit [Fintype R] [DecidableEq R] in
theorem gaussianOrbitMatrix_mulVec (e : R × A → D) (g : D → ℝ) (r : R) :
    (gaussianOrbitMatrix e).mulVec g r =
      (Real.sqrt (Fintype.card A : ℝ))⁻¹ * ∑ a, g (e (r,a)) := by
  classical
  unfold gaussianOrbitMatrix Matrix.mulVec dotProduct
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, mul_ite]

omit [Fintype R] in
theorem gaussianOrbitMatrix_overlap (e : R × A → D) (he : Function.Injective e)
    (r s : R) :
    (∑ d : D, (∑ a : A, if e (r,a) = d then (1 : ℝ) else 0) *
      (∑ b : A, if e (s,b) = d then (1 : ℝ) else 0)) =
      if r = s then (Fintype.card A : ℝ) else 0 := by
  classical
  have hdelta (a b : A) :
      (∑ d : D, (if e (r,a) = d then (1 : ℝ) else 0) *
        (if e (s,b) = d then 1 else 0)) = if r = s ∧ a = b then 1 else 0 := by
    simp only [ite_mul, one_mul, zero_mul]
    simp [eq_comm, he.eq_iff, Prod.mk.injEq]
  calc
    _ = ∑ a : A, ∑ b : A, ∑ d : D,
        (if e (r,a) = d then (1 : ℝ) else 0) *
          (if e (s,b) = d then 1 else 0) := by
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ b : A, if r = s ∧ a = b then (1 : ℝ) else 0 := by
      simp_rw [hdelta]
    _ = _ := by
      by_cases hrs : r = s <;> simp [hrs]

omit [Fintype R] in
theorem gaussianOrbitMatrix_orthonormal [Nonempty A]
    (e : R × A → D) (he : Function.Injective e) :
    gaussianOrbitMatrix e * (gaussianOrbitMatrix e).transpose = 1 := by
  classical
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card A : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, gaussianOrbitMatrix]
  calc
    _ = ((Real.sqrt (Fintype.card A : ℝ))⁻¹)^2 *
        (∑ d : D, (∑ a : A, if e (r,a) = d then (1 : ℝ) else 0) *
          (∑ b : A, if e (s,b) = d then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ((Real.sqrt (Fintype.card A : ℝ))⁻¹)^2 *
        (if r = s then (Fintype.card A : ℝ) else 0) := by
      rw [gaussianOrbitMatrix_overlap e he]
    _ = _ := by
      by_cases hrs : r = s
      · simp only [hrs, ite_true]
        field_simp
      · simp [hrs]

theorem gaussianOrbitMatrix_projection_law [Nonempty A]
    (e : R × A → D) (he : Function.Injective e) :
    MeasurePreserving (gaussianOrbitMatrix e).mulVec
      (standardGaussianVector D) (standardGaussianVector R) :=
  ⟨measurable_matrix_mulVec _,gaussian_orthonormal_projection_law _
    (gaussianOrbitMatrix_orthonormal e he)⟩

end OrbitProjection
end AmpLean
