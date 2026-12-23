import AmpLean.GaussianAffineMoments
import AmpLean.SubarrayNormalization
import AmpLean.GaussianCoordinateProjection

/-! Gaussian affine moments on a row group, computed in the full noise space.
The normalized full-field coupling is converted to group averages explicitly. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000

theorem gaussian_subarray_second_moment {Θ D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (m : (n : ℕ) → Θ n → U n → ℝ) (hm : ∀ n i, Measurable (fun θ => m n θ i))
    (L c : ℝ)
    (hmean : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (m n θ i)^2)) L)
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => (m n z.1 i + c * z.2 (e n i))^2)) (L+c^2) := by
  have h := gaussian_affine_second_moment_probability_limit ν m hm (fun _ _ => c) L c hmean
    (probabilityLimit_deterministic ν (fun _ => c) c tendsto_const_nhds) hdim
  have hmeas (n : ℕ) : Measurable (fun z : Θ n × (U n → ℝ) =>
      finiteRowAverage (fun i => (m n z.1 i + c * z.2 i)^2)) := by
    unfold finiteRowAverage
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    have hmi : Measurable (fun z : Θ n × (U n → ℝ) => m n z.1 i) :=
      (hm n i).comp measurable_fst
    have hgi : Measurable (fun z : Θ n × (U n → ℝ) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (hmi.add (measurable_const.mul hgi)).pow_const 2
  exact probabilityLimit_measurePreserving
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n => (ν n).prod (standardGaussianVector (U n)))
    (fun n (z : Θ n × (D n → ℝ)) => (z.1, fun i => z.2 (e n i)))
    (fun n => standardGaussianVector_history_projection (ν n) (e n) (he n))
    (fun n (z : Θ n × (U n → ℝ)) => finiteRowAverage (fun i => (m n z.1 i + c * z.2 i)^2))
    hmeas (L+c^2) h

theorem gaussian_subarray_cross_moment {Θ D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (u m : (n : ℕ) → Θ n → U n → ℝ)
    (hu : ∀ n i, Measurable (fun θ => u n θ i))
    (hm : ∀ n i, Measurable (fun θ => m n θ i)) (L A c : ℝ)
    (henergy : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (u n θ i)^2)) L)
    (hcross : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => u n θ i * m n θ i)) A)
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => u n z.1 i * (m n z.1 i + c * z.2 (e n i)))) A := by
  have h := gaussian_affine_history_cross_probability_limit ν u m hu (fun _ _ => c) L A c
    henergy hcross (probabilityLimit_deterministic ν (fun _ => c) c tendsto_const_nhds) hdim
  have hmeas (n : ℕ) : Measurable (fun z : Θ n × (U n → ℝ) =>
      finiteRowAverage (fun i => u n z.1 i * (m n z.1 i + c * z.2 i))) := by
    unfold finiteRowAverage
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    have hui : Measurable (fun z : Θ n × (U n → ℝ) => u n z.1 i) :=
      (hu n i).comp measurable_fst
    have hmi : Measurable (fun z : Θ n × (U n → ℝ) => m n z.1 i) :=
      (hm n i).comp measurable_fst
    have hgi : Measurable (fun z : Θ n × (U n → ℝ) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact hui.mul (hmi.add (measurable_const.mul hgi))
  exact probabilityLimit_measurePreserving
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n => (ν n).prod (standardGaussianVector (U n)))
    (fun n (z : Θ n × (D n → ℝ)) => (z.1, fun i => z.2 (e n i)))
    (fun n => standardGaussianVector_history_projection (ν n) (e n) (he n))
    (fun n (z : Θ n × (U n → ℝ)) => finiteRowAverage (fun i => u n z.1 i * (m n z.1 i + c * z.2 i)))
    hmeas A h

theorem coupled_subarray_second_moment {Θ D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (m : (n : ℕ) → Θ n → U n → ℝ) (hm : ∀ n i, Measurable (fun θ => m n θ i))
    (L c lam : ℝ) (hlam : 0 < lam)
    (hmean : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (m n θ i)^2)) L)
    (hprop : Tendsto (fun n => (Fintype.card (U n) : ℝ) / Fintype.card (D n)) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X Y : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (hY : ∀ n z i, Real.sqrt (Fintype.card (D n)) * Y n z (e n i) =
      m n z.1 i + c * z.2 (e n i))
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i-Y n z i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : U n =>
        (Real.sqrt (Fintype.card (D n)) * X n z (e n i))^2)) (L+c^2) := by
  apply row_second_moment_coupling_probability_limit
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n z (i : U n) => Real.sqrt (Fintype.card (D n)) * X n z (e n i))
    (fun n z (i : U n) => Real.sqrt (Fintype.card (D n)) * Y n z (e n i)) (L+c^2)
    (subarray_error_probability_limit _ e he X Y lam hlam hprop herr)
  simpa only [hY] using gaussian_subarray_second_moment ν e he m hm L c hmean
    (subarray_card_tendsto_atTop lam hlam hprop hdim)

theorem coupled_subarray_cross_moment {Θ D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (u m : (n : ℕ) → Θ n → U n → ℝ)
    (hu : ∀ n i, Measurable (fun θ => u n θ i))
    (hm : ∀ n i, Measurable (fun θ => m n θ i)) (L A c lam : ℝ) (hlam : 0 < lam)
    (henergy : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (u n θ i)^2)) L)
    (hcross : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => u n θ i * m n θ i)) A)
    (hprop : Tendsto (fun n => (Fintype.card (U n) : ℝ) / Fintype.card (D n)) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X Y : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (hY : ∀ n z i, Real.sqrt (Fintype.card (D n)) * Y n z (e n i) =
      m n z.1 i + c * z.2 (e n i))
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i-Y n z i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : U n =>
        u n z.1 i * (Real.sqrt (Fintype.card (D n)) * X n z (e n i)))) A := by
  have hU := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n))
    (fun n θ => finiteRowAverage (fun i : U n => (u n θ i)^2)) L henergy
  apply row_cross_moment_coupling_probability_limit
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n z (i : U n) => u n z.1 i)
    (fun n z (i : U n) => Real.sqrt (Fintype.card (D n)) * X n z (e n i))
    (fun n z (i : U n) => Real.sqrt (Fintype.card (D n)) * Y n z (e n i)) L A
    (subarray_error_probability_limit _ e he X Y lam hlam hprop herr)
    hU
  simpa only [hY] using gaussian_subarray_cross_moment ν e he u m hu hm L A c henergy hcross
    (subarray_card_tendsto_atTop lam hlam hprop hdim)

end AmpLean
