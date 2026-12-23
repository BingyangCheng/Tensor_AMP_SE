import AmpLean.GaussianCoordinateProjection
import AmpLean.SubarrayNormalization
import AmpLean.RowLawTransfer

/-! Gaussian row extensions inside the full history/noise probability space.
A row group is selected by an injective index map; different groups may later
use different fixed update maps. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem boundedLipschitzRowLimit_gaussian_subarray {Θ D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)] {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (H : (n : ℕ) → Θ n → U n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z i => (H n z.1 i,z.2 (e n i))) (ρ.prod (gaussianReal 0 1)) := by
  have hg := boundedLipschitzRowLimit_gaussian_extension ν H hH ρ hrow hdim
  exact boundedLipschitzRowLimit_measurePreserving _ _ _
    (fun n => standardGaussianVector_history_projection (ν n) (e n) (he n))
    (fun n z i => (H n z.1 i,z.2 i))
    (fun n i => ((hH n i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)) _ hg

theorem boundedLipschitzRowLimit_coupled_gaussian_subarray {Θ D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (H : (n : ℕ) → Θ n → U n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => (Fintype.card (U n) : ℝ) / Fintype.card (D n)) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (f : E×ℝ → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f)
    (X Y : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (hY : ∀ n z i, Real.sqrt (Fintype.card (D n))*Y n z (e n i) = f (H n z.1 i,z.2 (e n i)))
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i-Y n z i)^2) 0) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z i => (H n z.1 i,Real.sqrt (Fintype.card (D n))*X n z (e n i)))
      ((ρ.prod (gaussianReal 0 1)).map (fun z : E×ℝ => (z.1,f z))) := by
  have hg := boundedLipschitzRowLimit_gaussian_subarray ν e he H hH ρ hrow
    (subarray_card_tendsto_atTop lam hlam hprop hdim)
  have hu := boundedLipschitzRowLimit_map _ _ _ hg (fun z : E×ℝ => (z.1,f z))
    (max 1 K) (lipschitz_keep_history f K hf)
  apply boundedLipschitzRowLimit_scalar_coupling _ (fun n z i => H n z.1 i) _
    (fun n z i => Real.sqrt (Fintype.card (D n))*Y n z (e n i)) _
    (by simpa only [hY] using hu)
  exact subarray_error_probability_limit _ e he X Y lam hlam hprop herr

end AmpLean
