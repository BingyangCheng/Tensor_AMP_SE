import AmpLean.RowSecondMomentTruncation
import AmpLean.ProbabilityApproximation

/-! Bounded Lipschitz row convergence plus convergence of the second norm
moment implies convergence against every order-two pseudo-Lipschitz test.
The conclusion is a test-function statement, not a formal Wasserstein metric. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean

def PseudoLipschitzTwoRowLimit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) (H : (n : ℕ) → Θ n → D n → E)
    (ρ : Measure E) : Prop :=
  ∀ (f : E → ℝ) (L : ℝ≥0), PseudoLipschitzTwoWith L f →
    ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => f (H n θ i))) (∫ x, f x ∂ρ)

theorem boundedLipschitzRowLimit_pseudoLipschitzTwo {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → E) (ρ : Measure E) [IsFiniteMeasure ρ]
    (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hsecond : Integrable (fun x : E => ‖x‖^2) ρ)
    (hmoment : ProbabilityLimit ν
      (fun n θ => finiteRowAverage (fun i => ‖H n θ i‖^2)) (∫ x : E, ‖x‖^2 ∂ρ)) :
    PseudoLipschitzTwoRowLimit ν H ρ := by
  intro f L hf
  obtain ⟨C, hC, hgrowth⟩ := hf.quadratic_bound
  let r : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) + 1
  have hrone (k : ℕ) : 1 ≤ (r k : ℝ) := by
    change 1 ≤ (k : ℝ) + 1
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hr : Tendsto (fun k => (r k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp [r]; simp only [NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_one]; linarith) tendsto_natCast_atTop_atTop
  choose g hglip hgbound hgeq using
    (fun k => pseudoLipschitzTwo_bounded_extension f L hf C hC hgrowth (2 * r k))
  have hdom : Integrable (fun x : E => C * (1 + ‖x‖^2)) ρ :=
    ((integrable_const (1 : ℝ)).add hsecond).const_mul C
  have hgdom (k : ℕ) (x : E) : |g k x| ≤ C * (1 + ‖x‖^2) :=
    bounded_extension_quadratic_bound f (g k) C hC (2 * r k) hgrowth (hgbound k) (hgeq k) x
  have hglimit : Tendsto (fun k => ∫ x, g k x ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : E => C * (1 + ‖x‖^2))
      (fun k => (hglip k).continuous.measurable.aestronglyMeasurable) hdom
    · intro k
      exact Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hgdom k x)
    · apply Filter.Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (eventually_ge_atTop ‖x‖)] with k hk
      have hmem : ‖x‖ ≤ ((2 * r k : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat]
        linarith [(r k).coe_nonneg]
      exact (hgeq k x hmem).symm
  let T : ℕ → (n : ℕ) → Θ n → ℝ := fun k n θ => 4 * C *
    (finiteRowAverage (fun i => ‖H n θ i‖^2) -
      finiteRowAverage (fun i => clippedNormSquare (r k) (H n θ i)))
  let t : ℕ → ℝ := fun k => 4 * C *
    ((∫ x : E, ‖x‖^2 ∂ρ) - ∫ x, clippedNormSquare (r k) x ∂ρ)
  apply probabilityLimit_of_approximations ν _
    (fun k n θ => finiteRowAverage (fun i => g k (H n θ i))) T
    (fun k => ∫ x, g k x ∂ρ) t (∫ x, f x ∂ρ)
  · intro k
    exact hrow (g k) (L * (1 + 2 * (2 * r k))) (hglip k)
      (C * (1 + ((2 * r k : ℝ≥0) : ℝ)^2)) (hgbound k)
  · intro k
    exact probabilityLimit_continuousAt ν _ _
      (row_second_moment_deficit_limit ν H ρ hrow hmoment (r k))
      (fun z : ℝ => 4 * C * z) (by fun_prop)
  · exact hglimit
  · have hc := clippedNormSquare_integral_limit ρ hsecond r hr
    have hd : Tendsto (fun _ : ℕ => ∫ x : E, ‖x‖^2 ∂ρ) atTop
        (𝓝 (∫ x : E, ‖x‖^2 ∂ρ)) := tendsto_const_nhds
    simpa only [t, sub_self, mul_zero] using
      (hd.sub hc).const_mul (4 * C)
  · intro k n θ
    apply finiteRowAverage_test_error (H n θ) f (g k) (4 * C) (r k)
    intro x
    apply bounded_extension_tail_bound f (g k) C hC (r k) (hrone k) hgrowth
    · simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hgbound k
    · simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hgeq k

end AmpLean
