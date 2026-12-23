import AmpLean.GaussianRowExtension
import AmpLean.RowLipschitzCoupling

/-! Bounded-Lipschitz row limits under fixed Lipschitz updates and vanishing
normalized scalar-field coupling error. Second-moment convergence is separate. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem boundedLipschitzRowLimit_map {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (ν : (n : ℕ) → Measure (Θ n)) (H : (n : ℕ) → Θ n → D n → E)
    (ρ : Measure E) (hrow : BoundedLipschitzRowLimit ν H ρ)
    (f : E → F) (L : ℝ≥0) (hf : LipschitzWith L f) :
    BoundedLipschitzRowLimit ν (fun n θ i => f (H n θ i)) (ρ.map f) := by
  intro φ K hφ C hC
  rw [integral_map hf.continuous.measurable.aemeasurable hφ.continuous.measurable.aestronglyMeasurable]
  exact hrow (φ ∘ f) (K * L) (hφ.comp hf) C (fun x => hC (f x))

theorem boundedLipschitzRowLimit_scalar_coupling {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → E) (X Y : (n : ℕ) → Θ n → D n → ℝ)
    (ρ : Measure (E × ℝ))
    (hY : BoundedLipschitzRowLimit ν (fun n θ i => (H n θ i,Y n θ i)) ρ)
    (herr : ProbabilityLimit ν (fun n θ => finiteRowAverage
      (fun i => (X n θ i - Y n θ i)^2)) 0) :
    BoundedLipschitzRowLimit ν (fun n θ i => (H n θ i,X n θ i)) ρ := by
  intro φ K hφ C hC
  have hLip (n : ℕ) (θ : Θ n) (i : D n) :
      LipschitzWith K (fun x : ℝ => φ (H n θ i,x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
      hφ.dist_le_mul (H n θ i,x) (H n θ i,y)
  have he := lipschitz_row_average_coupling_probability_limit ν
    (fun n θ i x => φ (H n θ i,x)) K hLip X Y herr
  have hy := hY φ K hφ C hC
  have h := probabilityLimit_continuousAt _ _ (0,∫ x, φ x ∂ρ)
    (probabilityLimit_prod _ _ _ _ _ he hy) (fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  simpa only [sub_add_cancel, zero_add] using h

theorem lipschitz_keep_history {E : Type*} [PseudoMetricSpace E]
    (f : E × ℝ → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) :
    LipschitzWith (max 1 K) (fun z : E × ℝ => (z.1,f z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Prod.dist_eq]
  apply max_le
  · have h₁ : (1 : ℝ) ≤ ((max 1 K : ℝ≥0) : ℝ) := by exact_mod_cast le_max_left (1 : ℝ≥0) K
    calc
      dist x.1 y.1 ≤ dist x y := le_max_left _ _
      _ ≤ ((max 1 K : ℝ≥0) : ℝ) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  · exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_right (1 : ℝ≥0) K) dist_nonneg)

theorem boundedLipschitzRowLimit_coupled_gaussian_update {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (f : E × ℝ → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f)
    (X : (n : ℕ) → Θ n × (D n → ℝ) → D n → ℝ)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => (X n z i - f (H n z.1 i,z.2 i))^2)) 0) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z i => (H n z.1 i,X n z i))
      ((ρ.prod (gaussianReal 0 1)).map (fun z => (z.1,f z))) := by
  have hbase := boundedLipschitzRowLimit_gaussian_extension ν H hH ρ hrow hdim
  have hy := boundedLipschitzRowLimit_map _ _ _ hbase (fun z => (z.1,f z))
    (max 1 K) (lipschitz_keep_history f K hf)
  exact boundedLipschitzRowLimit_scalar_coupling _ _ X _ _ hy herr

end AmpLean
