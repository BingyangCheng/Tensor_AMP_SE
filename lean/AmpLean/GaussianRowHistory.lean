import AmpLean.GaussianRowAverage
import AmpLean.HistoryKernelBounds
import AmpLean.ProbabilityHistoryLift
import AmpLean.SourceHistoryInnovationCoupling

/-! Conditional concentration of bounded row averages integrated over an
arbitrary history law. Convergence of the conditional means is a separate input. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
section RowHistory
variable {Θ D : Type*} [MeasurableSpace Θ] [Fintype D]

theorem measurable_gaussianRowMean (ψ : Θ → D → ℝ → ℝ)
    (hψ : ∀ i, Measurable (fun z : Θ × ℝ => ψ z.1 i z.2)) :
    Measurable (fun θ => gaussianRowMean (ψ θ)) := by
  unfold gaussianRowMean finiteRowAverage
  apply Measurable.const_mul
  exact Finset.measurable_sum _ (fun i _ =>
    ((hψ i).stronglyMeasurable.integral_prod_right').measurable)

theorem gaussian_history_row_average_tail [Nonempty D]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (ψ : Θ → D → ℝ → ℝ)
    (hψ : ∀ i, Measurable (fun z : Θ × ℝ => ψ z.1 i z.2))
    (C : ℝ) (hC : ∀ θ i z, |ψ θ i z| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    (ν.prod (standardGaussianVector D)).real {z |
      ε ≤ |finiteRowAverage (fun i => ψ z.1 i (z.2 i)) - gaussianRowMean (ψ z.1)|} ≤
        C^2 / ((Fintype.card D : ℝ) * ε^2) := by
  have hm : Measurable (fun z : Θ × (D → ℝ) =>
      finiteRowAverage (fun i => ψ z.1 i (z.2 i))) := by
    unfold finiteRowAverage
    exact (Finset.measurable_sum _ (fun i _ => (hψ i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).const_mul _
  have ht := history_product_event_bound_real ν (standardGaussianVector D)
    Set.univ MeasurableSet.univ _
    (measurableSet_le measurable_const
      ((hm.sub ((measurable_gaussianRowMean ψ hψ).comp measurable_fst)).abs))
    (C^2 / ((Fintype.card D : ℝ) * ε^2)) (by positivity) (by
      intro θ hθ
      simpa only [Set.mem_setOf_eq] using gaussian_row_average_tail (ψ θ)
        (fun i => (hψ i).comp (measurable_const.prodMk measurable_id)) C (hC θ) ε hε)
  simpa only [Set.compl_univ, measureReal_empty, add_zero] using ht

end RowHistory

theorem gaussian_history_row_average_fluctuation {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (ψ : (n : ℕ) → Θ n → D n → ℝ → ℝ)
    (hψ : ∀ n i, Measurable (fun z : Θ n × ℝ => ψ n z.1 i z.2))
    (C : ℝ) (hC : ∀ n θ i z, |ψ n θ i z| ≤ C)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n))) (fun n z =>
      finiteRowAverage (fun i => ψ n z.1 i (z.2 i)) - gaussianRowMean (ψ n z.1)) 0 := by
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  apply localized_dimension_tail_tendsto _ (fun _ => 0) _ (C^2) (ε^2) (sq_pos_of_pos hε)
    (fun _ => measureReal_nonneg) _ hdim tendsto_const_nhds
  intro n
  simpa only [add_zero] using gaussian_history_row_average_tail (ν n) (ψ n) (hψ n)
    C (hC n) ε hε

theorem gaussian_history_row_average_limit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (ψ : (n : ℕ) → Θ n → D n → ℝ → ℝ)
    (hψ : ∀ n i, Measurable (fun z : Θ n × ℝ => ψ n z.1 i z.2))
    (C : ℝ) (hC : ∀ n θ i z, |ψ n θ i z| ≤ C)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (L : ℝ) (hmean : ProbabilityLimit ν (fun n θ => gaussianRowMean (ψ n θ)) L) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => ψ n z.1 i (z.2 i))) L := by
  have hf := gaussian_history_row_average_fluctuation ν ψ hψ C hC hdim
  have hm := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) _ L hmean
  have h := probabilityLimit_continuousAt _ _ (0,L)
    (probabilityLimit_prod _ _ _ 0 L hf hm) (fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  simpa only [sub_add_cancel, zero_add] using h

end AmpLean
