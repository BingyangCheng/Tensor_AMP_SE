import AmpLean.GaussianRowExtension

/-! Probability limits under measurable measure-preserving changes of sample
space. Measurability of the tested statistic is explicit in the pullback. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem probabilityLimit_deterministic {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (c : ℕ → E) (x : E)
    (hc : Tendsto c atTop (𝓝 x)) : ProbabilityLimit μ (fun n _ => c n) x := by
  intro ε hε
  have ht : ∀ᶠ n in atTop, dist (c n) x < ε := (Metric.tendsto_nhds.mp hc) ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [ht] with n hn
  have he : {ω : Ω n | ε ≤ dist (c n) x} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le_of_gt hn
  simp only [he, measureReal_empty]

theorem probabilityLimit_measurePreserving {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (ν : (n : ℕ) → Measure (Θ n))
    (p : (n : ℕ) → Ω n → Θ n) (hp : ∀ n, MeasurePreserving (p n) (μ n) (ν n))
    (X : (n : ℕ) → Θ n → E) (hX : ∀ n, Measurable (X n)) (x : E)
    (hlim : ProbabilityLimit ν X x) :
    ProbabilityLimit μ (fun n ω => X n (p n ω)) x := by
  intro ε hε
  have he (n : ℕ) : (μ n).real {ω | ε ≤ dist (X n (p n ω)) x} =
      (ν n).real {θ | ε ≤ dist (X n θ) x} := by
    have hm : Measurable (fun θ => dist (X n θ) x) :=
      (show Continuous (fun y : E => dist y x) from continuous_id.dist continuous_const).measurable.comp (hX n)
    exact congrArg ENNReal.toReal ((hp n).measure_preimage
      (measurableSet_le measurable_const hm).nullMeasurableSet)
  simpa only [he] using hlim ε hε

theorem boundedLipschitzRowLimit_measurePreserving {Ω Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (ν : (n : ℕ) → Measure (Θ n))
    (p : (n : ℕ) → Ω n → Θ n) (hp : ∀ n, MeasurePreserving (p n) (μ n) (ν n))
    (H : (n : ℕ) → Θ n → D n → E) (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) (hrow : BoundedLipschitzRowLimit ν H ρ) :
    BoundedLipschitzRowLimit μ (fun n ω i => H n (p n ω) i) ρ := by
  intro φ K hφ C hC
  exact probabilityLimit_measurePreserving μ ν p hp _
    (fun n => (Finset.measurable_sum _ (fun i _ => hφ.continuous.measurable.comp (hH n i))).const_mul _)
    _ (hrow φ K hφ C hC)

end AmpLean
