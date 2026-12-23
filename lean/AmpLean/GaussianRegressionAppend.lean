import AmpLean.GaussianConditioning
import AmpLean.SourceSpeciesRows

/-! Appending a scalar regression with fresh independent Gaussian noise is
a single linear image of a larger standard Gaussian vector. -/

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace AmpLean

noncomputable def appendGaussianRegression {R : Type*} [Fintype R]
    (β : R → ℝ) (c : ℝ) (z : (R → ℝ) × ℝ) : Option R → ℝ :=
  fun r => r.elim (gaussianRegressionRow β c z) z.1

noncomputable def gaussianRegressionFactor {D R : Type*} [Fintype R]
    (L : Matrix R D ℝ) (β : R → ℝ) (c : ℝ) : Matrix (Option R) (Option D) ℝ :=
  fun r d => r.elim (d.elim c (fun j => ∑ i, β i * L i j))
    (fun i => d.elim 0 (L i))

theorem measurable_appendGaussianRegression {R : Type*} [Fintype R]
    (β : R → ℝ) (c : ℝ) : Measurable (appendGaussianRegression β c) := by
  apply measurable_pi_lambda
  intro r
  cases r with
  | none => exact (gaussianRegressionRow_lipschitz β c).continuous.measurable
  | some r => exact (measurable_pi_apply r).comp measurable_fst

theorem gaussianRegressionFactor_mulVec {D R : Type*} [Fintype D] [Fintype R]
    (L : Matrix R D ℝ) (β : R → ℝ) (c : ℝ) (g : Option D → ℝ) :
    (gaussianRegressionFactor L β c).mulVec g =
      appendGaussianRegression β c (L.mulVec (fun j => g (some j)), g none) := by
  funext r
  cases r with
  | some r => simp [gaussianRegressionFactor, appendGaussianRegression, Matrix.mulVec,
      dotProduct, Fintype.sum_option]
  | none =>
    simp only [gaussianRegressionFactor, appendGaussianRegression, Matrix.mulVec, dotProduct,
      Fintype.sum_option, Option.elim, gaussianRegressionRow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem gaussianRegressionFactor_covariance_old {D R : Type*} [Fintype D] [Fintype R]
    (L : Matrix R D ℝ) (β : R → ℝ) (c : ℝ) (r t : R) :
    (gaussianRegressionFactor L β c * (gaussianRegressionFactor L β c).transpose)
      (some r) (some t) = (L * L.transpose) r t := by
  simp [gaussianRegressionFactor, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option]

theorem gaussianRegressionFactor_covariance_cross {D R : Type*} [Fintype D] [Fintype R]
    (L : Matrix R D ℝ) (β : R → ℝ) (c : ℝ) (r : R) :
    (gaussianRegressionFactor L β c * (gaussianRegressionFactor L β c).transpose)
      (some r) none = (L * L.transpose).mulVec β r := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gaussianRegressionFactor,
    Fintype.sum_option, Option.elim, zero_mul, zero_add, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gaussianRegressionFactor_covariance_new {D R : Type*} [Fintype D] [Fintype R]
    (L : Matrix R D ℝ) (β : R → ℝ) (c : ℝ) :
    (gaussianRegressionFactor L β c * (gaussianRegressionFactor L β c).transpose) none none =
      dotProduct β ((L * L.transpose).mulVec β) + c^2 := by
  have he : (∑ j, (∑ r, β r * L r j)^2) = dotProduct β ((L * L.transpose).mulVec β) := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using
      matrix_transpose_energy L β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gaussianRegressionFactor,
    Fintype.sum_option, Option.elim]
  change c * c + ∑ j, (∑ r, β r * L r j) * (∑ r, β r * L r j) = _
  simp only [← sq, he]
  ring

theorem gaussianRegressionFactor_product_law {D R : Type*} [Fintype D] [Fintype R]
    (L : Matrix R D ℝ) (β : R → ℝ) (c : ℝ) :
    (((standardGaussianVector D).map L.mulVec).prod (gaussianReal 0 1)).map
      (appendGaussianRegression β c) =
      (standardGaussianVector (Option D)).map (gaussianRegressionFactor L β c).mulVec := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option D => ℝ)
  have hnoise : ((standardGaussianVector D).prod (gaussianReal 0 1)).map e.symm =
      standardGaussianVector (Option D) := by
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option D => gaussianReal 0 1)
  have hp := Measure.map_prod_map (standardGaussianVector D) (gaussianReal 0 1)
    (measurable_matrix_mulVec L) measurable_id
  rw [Measure.map_id] at hp
  rw [hp, ← hnoise, Measure.map_map (measurable_appendGaussianRegression β c)
    ((measurable_matrix_mulVec L).prodMap measurable_id),
    Measure.map_map (measurable_matrix_mulVec _) e.symm.measurable]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [gaussianRegressionFactor_mulVec]
  rfl

end AmpLean
