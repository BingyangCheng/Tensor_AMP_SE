import AmpLean.PseudoLipschitzRowLimit

/-! Coordinate second moments give the required second norm moment for genuine
Euclidean rows. This uses PiLp 2, not the supremum norm on a function space. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem finiteRowAverage_euclidean_norm_sq {D R : Type*} [Fintype D] [Fintype R]
    (H : D → EuclideanSpace ℝ R) :
    finiteRowAverage (fun i => ‖H i‖^2) =
      ∑ r, finiteRowAverage (fun i => (H i r)^2) := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, finiteRowAverage]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem integral_euclidean_norm_sq {R : Type*} [Fintype R]
    (ρ : Measure (EuclideanSpace ℝ R))
    (hsecond : Integrable (fun x : EuclideanSpace ℝ R => ‖x‖^2) ρ) :
    (∫ x, ‖x‖^2 ∂ρ) = ∑ r, ∫ x : EuclideanSpace ℝ R, (x r)^2 ∂ρ := by
  have hi (r : R) : Integrable (fun x : EuclideanSpace ℝ R => (x r)^2) ρ := by
    have hc : Continuous (fun x : EuclideanSpace ℝ R => x r) :=
      (continuous_apply r).comp (PiLp.continuous_equiv 2 (fun _ : R => ℝ))
    apply hsecond.mono' (hc.pow 2).measurable.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := PiLp.norm_apply_le x r
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  exact integral_finset_sum _ (fun r _ => hi r)

theorem euclidean_row_second_moment_limit {Θ D : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [Fintype R]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → EuclideanSpace ℝ R)
    (ρ : Measure (EuclideanSpace ℝ R))
    (hsecond : Integrable (fun x : EuclideanSpace ℝ R => ‖x‖^2) ρ)
    (hcoord : ProbabilityLimit ν
      (fun n θ r => finiteRowAverage (fun i => (H n θ i r)^2))
      (fun r => ∫ x : EuclideanSpace ℝ R, (x r)^2 ∂ρ)) :
    ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => ‖H n θ i‖^2))
      (∫ x, ‖x‖^2 ∂ρ) := by
  rw [integral_euclidean_norm_sq ρ hsecond]
  have hc : Continuous (fun x : R → ℝ => ∑ r, x r) := by fun_prop
  simpa only [finiteRowAverage_euclidean_norm_sq] using
    probabilityLimit_continuousAt ν _ _ hcoord (fun x : R → ℝ => ∑ r, x r) hc.continuousAt

theorem boundedLipschitzRowLimit_euclidean_pseudoLipschitzTwo
    {Θ D : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [Fintype R]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → EuclideanSpace ℝ R)
    (ρ : Measure (EuclideanSpace ℝ R)) [IsFiniteMeasure ρ]
    (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hsecond : Integrable (fun x : EuclideanSpace ℝ R => ‖x‖^2) ρ)
    (hcoord : ProbabilityLimit ν
      (fun n θ r => finiteRowAverage (fun i => (H n θ i r)^2))
      (fun r => ∫ x : EuclideanSpace ℝ R, (x r)^2 ∂ρ)) :
    PseudoLipschitzTwoRowLimit ν H ρ := by
  exact boundedLipschitzRowLimit_pseudoLipschitzTwo ν H ρ hrow hsecond
    (euclidean_row_second_moment_limit ν H ρ hsecond hcoord)

end AmpLean
