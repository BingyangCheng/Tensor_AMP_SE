import AmpLean.GaussianProjection

/-! An exact common-noise extension of an orthonormal Gaussian projection.
The lifted vector is a full standard Gaussian, and projecting it recovers
the prescribed original noise pointwise, including singular residuals. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section OrthonormalLift
variable {D R : Type*} [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]

noncomputable def gaussianOrthonormalLift (B : Matrix R D ℝ)
    (z : (R → ℝ) × (D → ℝ)) : D → ℝ :=
  B.transpose.mulVec z.1 + (1 - B.transpose * B).mulVec z.2

omit [DecidableEq R] in
theorem measurable_gaussianOrthonormalLift (B : Matrix R D ℝ) :
    Measurable (gaussianOrthonormalLift B) := by
  exact ((measurable_matrix_mulVec B.transpose).comp measurable_fst).add
    ((measurable_matrix_mulVec (1 - B.transpose * B)).comp measurable_snd)

theorem gaussianOrthonormalLift_projection (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) (z : (R → ℝ) × (D → ℝ)) :
    B.mulVec (gaussianOrthonormalLift B z) = z.1 := by
  have hres : B * (1 - B.transpose * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hB,
      Matrix.one_mul, sub_self]
  rw [gaussianOrthonormalLift, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hB, hres, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

omit [DecidableEq D] in
theorem gaussian_orthonormal_projection_law (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) :
    (standardGaussianVector D).map B.mulVec = standardGaussianVector R := by
  have h := gaussian_linear_image_eq_of_covariance_eq B (1 : Matrix R R ℝ)
    (by simpa using hB)
  have hI : (1 : Matrix R R ℝ).mulVec = id := by
    funext x
    exact Matrix.one_mulVec x
  rw [hI, Measure.map_id] at h
  exact h

theorem gaussianOrthonormalLift_joint_law (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) :
    ((standardGaussianVector R).prod (standardGaussianVector D)).map
      (fun z => (z.1,gaussianOrthonormalLift B z)) =
      (standardGaussianVector D).map (fun g => (B.mulVec g,g)) := by
  have hP : (B.transpose * B).transpose = B.transpose * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have h := gaussian_observation_joint_law B B.transpose hB hP
  rw [gaussian_orthonormal_projection_law B hB,
    gaussianObservationKernel_compProd] at h
  exact h.symm

theorem gaussianOrthonormalLift_law (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) :
    MeasurePreserving (gaussianOrthonormalLift B)
      ((standardGaussianVector R).prod (standardGaussianVector D))
      (standardGaussianVector D) := by
  refine ⟨measurable_gaussianOrthonormalLift B,?_⟩
  have h := congrArg (fun ρ : Measure ((R → ℝ) × (D → ℝ)) => ρ.map Prod.snd)
    (gaussianOrthonormalLift_joint_law B hB)
  dsimp only at h
  rw [Measure.map_map measurable_snd
      (measurable_fst.prodMk (measurable_gaussianOrthonormalLift B)),
    Measure.map_map measurable_snd
      (show Measurable (fun g : D → ℝ => (B.mulVec g,g)) from by
        exact (measurable_matrix_mulVec B).prodMk measurable_id)] at h
  change ((standardGaussianVector R).prod (standardGaussianVector D)).map
    (gaussianOrthonormalLift B) = (standardGaussianVector D).map id at h
  simpa only [Measure.map_id] using h

end OrthonormalLift
end AmpLean
