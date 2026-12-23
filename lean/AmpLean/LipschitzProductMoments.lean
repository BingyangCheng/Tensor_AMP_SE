import AmpLean.PseudoLipschitzMoments

/-! Products of Lipschitz row functions are PL(2), including nonzero values
at the origin. This supplies query overlaps and query/field cross moments. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 800000

theorem lipschitz_scalar_growth {E : Type*} [SeminormedAddCommGroup E]
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (x : E) :
    |f x| ≤ |f 0| + L * ‖x‖ := by
  have h := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  calc
    |f x| = |(f x-f 0)+f 0| := by ring_nf
    _ ≤ |f x-f 0| + |f 0| := abs_add _ _
    _ ≤ _ := by linarith

theorem lipschitz_product_pseudoLipschitzTwo {E : Type*} [SeminormedAddCommGroup E]
    {Lf Lg : ℝ≥0} {f g : E → ℝ} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) :
    ∃ L : ℝ≥0, PseudoLipschitzTwoWith L (fun x => f x*g x) := by
  refine ⟨Lg*‖f 0‖₊ + Lf*‖g 0‖₊ + Lf*Lg, ?_⟩
  intro x y
  have hfx := lipschitz_scalar_growth hf x
  have hgy := lipschitz_scalar_growth hg y
  have hdf := hf.dist_le_mul x y
  have hdg := hg.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hdf hdg
  have hA : 0 ≤ (Lg : ℝ)*|f 0| + Lf*|g 0| := by positivity
  have hB : 0 ≤ (Lf : ℝ)*Lg := by positivity
  simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
  calc
    |f x*g x-f y*g y| = |f x*(g x-g y)+(f x-f y)*g y| := by congr 1; ring
    _ ≤ |f x| * |g x-g y| + |f x-f y| * |g y| := by
      simpa only [abs_mul] using abs_add (f x*(g x-g y)) ((f x-f y)*g y)
    _ ≤ (|f 0|+Lf*‖x‖)*(Lg*‖x-y‖) + (Lf*‖x-y‖)*(|g 0|+Lg*‖y‖) :=
      add_le_add (mul_le_mul hfx hdg (abs_nonneg _) (by positivity))
        (mul_le_mul hdf hgy (abs_nonneg _) (by positivity))
    _ = ((Lg*|f 0|+Lf*|g 0|) + (Lf*Lg)*(‖x‖+‖y‖))*‖x-y‖ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [norm_nonneg x, norm_nonneg y]

theorem PseudoLipschitzTwoRowLimit.lipschitz_product {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) (H : (n : ℕ) → Θ n → D n → E)
    (ρ : Measure E) (hrow : PseudoLipschitzTwoRowLimit ν H ρ)
    {Lf Lg : ℝ≥0} {f g : E → ℝ} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) :
    ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => f (H n θ i)*g (H n θ i)))
      (∫ x, f x*g x ∂ρ) := by
  obtain ⟨L,hL⟩ := lipschitz_product_pseudoLipschitzTwo hf hg
  exact hrow (fun x : E => f x*g x) L hL

theorem lipschitz_product_integrable {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [IsFiniteMeasure ρ]
    (hsecond : Integrable (fun x : E => ‖x‖^2) ρ)
    {Lf Lg : ℝ≥0} {f g : E → ℝ} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) :
    Integrable (fun x => f x*g x) ρ := by
  obtain ⟨L,hL⟩ := lipschitz_product_pseudoLipschitzTwo hf hg
  exact hL.integrable ρ hsecond

end AmpLean
