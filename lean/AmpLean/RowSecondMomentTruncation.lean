import AmpLean.PseudoLipschitzTruncation
import AmpLean.GaussianRowExtension
import AmpLean.ProbabilityProducts

/-! The second-moment deficit after a bounded Lipschitz truncation controls
row-test errors. Its population limit vanishes as the truncation radius grows. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem PseudoLipschitzTwoWith.integrable {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [IsFiniteMeasure ρ]
    {L : ℝ≥0} {f : E → ℝ} (hf : PseudoLipschitzTwoWith L f)
    (hsecond : Integrable (fun x : E => ‖x‖^2) ρ) : Integrable f ρ := by
  obtain ⟨C, hC, hbound⟩ := hf.quadratic_bound
  exact (((integrable_const (1 : ℝ)).add hsecond).const_mul C).mono'
    hf.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hbound x))

theorem clippedNormSquare_integrable {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [IsFiniteMeasure ρ]
    (r : ℝ≥0) : Integrable (clippedNormSquare (E := E) r) ρ := by
  apply (integrable_const ((r : ℝ)^2)).mono'
    (clippedNormSquare_lipschitz r).continuous.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (clippedNormSquare_bounds r x).1]
      using (clippedNormSquare_bounds r x).2.2)

theorem clippedNormSquare_integral_limit {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E)
    (hsecond : Integrable (fun x : E => ‖x‖^2) ρ)
    (r : ℕ → ℝ≥0) (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop) :
    Tendsto (fun k => ∫ x, clippedNormSquare (r k) x ∂ρ) atTop
      (𝓝 (∫ x : E, ‖x‖^2 ∂ρ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : E => ‖x‖^2)
    (fun k => (clippedNormSquare_lipschitz (r k)).continuous.measurable.aestronglyMeasurable)
    hsecond
  · intro k
    exact Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (clippedNormSquare_bounds (r k) x).1]
        using (clippedNormSquare_bounds (r k) x).2.1)
  · apply Filter.Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hr.eventually (eventually_ge_atTop ‖x‖)] with k hk
    simp only [clippedNormSquare, min_eq_left hk]

theorem row_second_moment_deficit_limit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → E) (ρ : Measure E)
    (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hmoment : ProbabilityLimit ν
      (fun n θ => finiteRowAverage (fun i => ‖H n θ i‖^2)) (∫ x : E, ‖x‖^2 ∂ρ))
    (r : ℝ≥0) :
    ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => ‖H n θ i‖^2) -
      finiteRowAverage (fun i => clippedNormSquare r (H n θ i)))
      ((∫ x : E, ‖x‖^2 ∂ρ) - ∫ x, clippedNormSquare r x ∂ρ) := by
  have hc := hrow (clippedNormSquare r) (2 * r) (clippedNormSquare_lipschitz r)
    ((r : ℝ)^2) (fun x => by
      rw [abs_of_nonneg (clippedNormSquare_bounds r x).1]
      exact (clippedNormSquare_bounds r x).2.2)
  exact probabilityLimit_continuousAt ν _ _
    (probabilityLimit_prod ν _ _ _ _ hmoment hc) (fun z : ℝ × ℝ => z.1 - z.2) (by fun_prop)

theorem finiteRowAverage_test_error {D E : Type*} [Fintype D]
    [SeminormedAddCommGroup E] (H : D → E) (f g : E → ℝ) (C : ℝ) (r : ℝ≥0)
    (hbound : ∀ x, |f x - g x| ≤ C * (‖x‖^2 - clippedNormSquare r x)) :
    |finiteRowAverage (fun i => f (H i)) - finiteRowAverage (fun i => g (H i))| ≤
      C * (finiteRowAverage (fun i => ‖H i‖^2) -
        finiteRowAverage (fun i => clippedNormSquare r (H i))) := by
  have he : finiteRowAverage (fun i => f (H i)) - finiteRowAverage (fun i => g (H i)) =
      (Fintype.card D : ℝ)⁻¹ * ∑ i, (f (H i) - g (H i)) := by
    simp only [finiteRowAverage, Finset.sum_sub_distrib, mul_sub]
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ (Fintype.card D : ℝ)⁻¹ by positivity)]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ i, |f (H i) - g (H i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ i, C * (‖H i‖^2 - clippedNormSquare r (H i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hbound (H i))) (by positivity)
    _ = _ := by simp only [finiteRowAverage, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]; ring

theorem bounded_extension_quadratic_bound {E : Type*} [SeminormedAddCommGroup E]
    (f g : E → ℝ) (C : ℝ) (hC : 0 ≤ C) (R : ℝ≥0)
    (hf : ∀ x, |f x| ≤ C * (1 + ‖x‖^2))
    (hg : ∀ x, |g x| ≤ C * (1 + (R : ℝ)^2))
    (heq : ∀ x, ‖x‖ ≤ (R : ℝ) → g x = f x) (x : E) :
    |g x| ≤ C * (1 + ‖x‖^2) := by
  by_cases hx : ‖x‖ ≤ (R : ℝ)
  · rw [heq x hx]; exact hf x
  · exact (hg x).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [lt_of_not_ge hx, R.coe_nonneg, norm_nonneg x]) hC)

end AmpLean
