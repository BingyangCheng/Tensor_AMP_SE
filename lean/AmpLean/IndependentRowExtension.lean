import AmpLean.IndependentRowAverage
import AmpLean.RowLawTransfer
import AmpLean.ProbabilityPullback

/-! Empirical bounded-Lipschitz row limits under independent finite-dimensional
augmentation. Restriction to a deterministic row subset uses the same full
noise array; independence of the original rows is not required. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1400000

noncomputable def independentIntegratedTest {E Z : Type*} [MeasurableSpace Z]
    (χ : Measure Z) (φ : E × Z → ℝ) (x : E) : ℝ := ∫ z, φ (x,z) ∂χ

theorem independentIntegratedTest_bound {E Z : Type*} [MeasurableSpace Z]
    (χ : Measure Z) [IsProbabilityMeasure χ] (φ : E × Z → ℝ)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C) (x : E) :
    |independentIntegratedTest χ φ x| ≤ C := by
  simpa only [independentIntegratedTest, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := χ) (f := fun z : Z => φ (x,z)) (C := C)
      (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hC (x,z)))

theorem independentIntegratedTest_lipschitz {E Z : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (χ : Measure Z) [IsProbabilityMeasure χ] (φ : E × Z → ℝ)
    (K : ℝ≥0) (hφ : LipschitzWith K φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    LipschitzWith K (independentIntegratedTest χ φ) := by
  have hi (x : E) : Integrable (fun z => φ (x,z)) χ := by
    have hm : Measurable (fun z : Z => φ (x,z)) :=
      hφ.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    exact (MemLp.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hC (x,z)))
        : MemLp (fun z => φ (x,z)) 2 χ).integrable (by norm_num)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, independentIntegratedTest, independentIntegratedTest,
    ← integral_sub (hi x) (hi y)]
  have h := norm_integral_le_of_norm_le_const (μ := χ)
    (f := fun z : Z => φ (x,z)-φ (y,z)) (C := (K : ℝ)*dist x y)
    (Filter.Eventually.of_forall (fun z : Z => show ‖φ (x,z)-φ (y,z)‖ ≤ K*dist x y from by
      simpa only [Real.norm_eq_abs, ← Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        using hφ.dist_le_mul (x,z) (y,z)))
  simpa only [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using h

theorem boundedLipschitzRowLimit_independent_extension {Θ D : ℕ → Type*} {E Z : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (χ : Measure Z) [IsProbabilityMeasure χ]
    (H : (n : ℕ) → Θ n → D n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (Measure.pi (fun _ : D n => χ)))
      (fun n z i => (H n z.1 i,z.2 i)) (ρ.prod χ) := by
  intro φ K hφ C hC
  apply independent_history_row_average_limit ν χ (fun n θ i z => φ (H n θ i,z))
    (fun n i => hφ.continuous.measurable.comp
      (((hH n i).comp measurable_fst).prodMk measurable_snd)) C
    (fun n θ i z => hC (H n θ i,z)) hdim
  have hi : Integrable φ (ρ.prod χ) :=
    (MemLp.of_bound hφ.continuous.measurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC x))
      : MemLp φ 2 (ρ.prod χ)).integrable (by norm_num)
  rw [integral_prod _ hi]
  exact hrow (independentIntegratedTest χ φ) K (independentIntegratedTest_lipschitz χ φ K hφ C hC)
    C (independentIntegratedTest_bound χ φ C hC)

theorem boundedLipschitzRowLimit_independent_subarray {Θ D U : ℕ → Type*} {E Z : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (χ : Measure Z) [IsProbabilityMeasure χ]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (H : (n : ℕ) → Θ n → U n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (Measure.pi (fun _ : D n => χ)))
      (fun n z i => (H n z.1 i,z.2 (e n i))) (ρ.prod χ) := by
  have h := boundedLipschitzRowLimit_independent_extension ν χ H hH ρ hrow hdim
  exact boundedLipschitzRowLimit_measurePreserving _ _ _
    (fun n => (MeasurePreserving.id (ν n)).prod (independentRows_projection χ (e n) (he n)))
    (fun n z i => (H n z.1 i,z.2 i))
    (fun n i => ((hH n i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)) _ h

end AmpLean
