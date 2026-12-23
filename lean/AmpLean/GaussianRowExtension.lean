import AmpLean.GaussianRowHistory

/-! A bounded-Lipschitz empirical row limit is preserved by adjoining one
independent standard Gaussian coordinate. This does not assert W2 convergence. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

def BoundedLipschitzRowLimit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) (H : (n : ℕ) → Θ n → D n → E)
    (ρ : Measure E) : Prop :=
  ∀ (φ : E → ℝ) (K : ℝ≥0), LipschitzWith K φ →
    ∀ (C : ℝ), (∀ x, |φ x| ≤ C) →
      ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => φ (H n θ i))) (∫ x, φ x ∂ρ)

noncomputable def gaussianIntegratedTest {E : Type*} (φ : E × ℝ → ℝ) (x : E) : ℝ :=
  ∫ z, φ (x,z) ∂gaussianReal 0 1

theorem gaussianIntegratedTest_bound {E : Type*} (φ : E × ℝ → ℝ)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C) (x : E) :
    |gaussianIntegratedTest φ x| ≤ C := by
  simpa only [gaussianIntegratedTest, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := fun z : ℝ => φ (x,z)) (C := C)
      (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hC (x,z)))

theorem gaussianIntegratedTest_lipschitz {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (φ : E × ℝ → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C) : LipschitzWith K (gaussianIntegratedTest φ) := by
  have hi (x : E) : Integrable (fun z => φ (x,z)) (gaussianReal 0 1) := by
    have hm : Measurable (fun z : ℝ => φ (x,z)) :=
      hφ.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    exact (MemLp.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hC (x,z)))
        : MemLp (fun z => φ (x,z)) 2 (gaussianReal 0 1)).integrable (by norm_num)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, gaussianIntegratedTest, gaussianIntegratedTest, ← integral_sub (hi x) (hi y)]
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun z : ℝ => φ (x,z) - φ (y,z)) (C := (K : ℝ) * dist x y)
    (Filter.Eventually.of_forall (fun z : ℝ => show ‖φ (x,z) - φ (y,z)‖ ≤ K * dist x y from by
      simpa only [Real.norm_eq_abs, ← Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        using hφ.dist_le_mul (x,z) (y,z)))
  simpa only [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using h

theorem boundedLipschitzRowLimit_gaussian_extension {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z i => (H n z.1 i,z.2 i)) (ρ.prod (gaussianReal 0 1)) := by
  intro φ K hφ C hC
  apply gaussian_history_row_average_limit ν (fun n θ i z => φ (H n θ i,z))
    (fun n i => hφ.continuous.measurable.comp
      (((hH n i).comp measurable_fst).prodMk measurable_snd)) C
    (fun n θ i z => hC (H n θ i,z)) hdim
  have hi : Integrable φ (ρ.prod (gaussianReal 0 1)) :=
    (MemLp.of_bound hφ.continuous.measurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC x))
      : MemLp φ 2 (ρ.prod (gaussianReal 0 1))).integrable (by norm_num)
  rw [integral_prod _ hi]
  exact hrow (gaussianIntegratedTest φ) K (gaussianIntegratedTest_lipschitz φ K hφ C hC)
    C (gaussianIntegratedTest_bound φ C hC)

end AmpLean
