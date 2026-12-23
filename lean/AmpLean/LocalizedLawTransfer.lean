import AmpLean.GaussianLocalization
import AmpLean.PseudoLipschitzRowLimit

/-! Equality of restricted joint laws transfers convergence in probability.
The exceptional set is controlled by its probability, not by moments of the
output there. This does not assert convergence of output expectations. -/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace AmpLean

/-- Matching good-event output laws bounds every measurable output-event
probability by its comparison probability plus the target's omitted mass. -/
theorem restricted_map_event_bound_real {Ω Θ Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (X : Ω → Z) (Y : Θ → Z) (hX : Measurable X) (hY : Measurable Y)
    (G : Set Ω) (H : Set Θ) (hG : MeasurableSet G)
    (hlaw : (μ.restrict G).map X = (ν.restrict H).map Y)
    (s : Set Z) (hs : MeasurableSet s) :
    μ.real (X ⁻¹' s) ≤ ν.real (Y ⁻¹' s) + μ.real Gᶜ := by
  have hbound : μ.map X s ≤ (μ.restrict G).map X s + μ Gᶜ := by
    simpa only [Set.preimage_id, Measure.map_id] using
      history_event_output_bound μ id measurable_id X hX G hG s
  rw [hlaw] at hbound
  have hmono : (ν.restrict H).map Y s ≤ ν.map Y s :=
    (Measure.map_mono Measure.restrict_le_self hY) s
  have h := hbound.trans (add_le_add_right hmono _)
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs] at h
  have ht := ENNReal.toReal_mono (by finiteness) h
  simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    using ht

/-- A measurable statistic has the same probability limit on two varying
spaces when the underlying output laws agree off a vanishing target event. -/
theorem probabilityLimit_of_restricted_map_eq {Ω Θ Z : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, MeasurableSpace (Z n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (X : (n : ℕ) → Ω n → Z n) (Y : (n : ℕ) → Θ n → Z n)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (G : (n : ℕ) → Set (Ω n)) (H : (n : ℕ) → Set (Θ n))
    (hG : ∀ n, MeasurableSet (G n))
    (hlaw : ∀ n, ((μ n).restrict (G n)).map (X n) =
      ((ν n).restrict (H n)).map (Y n))
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0))
    (g : (n : ℕ) → Z n → E) (hg : ∀ n, Measurable (g n)) (x : E)
    (hlim : ProbabilityLimit ν (fun n θ => g n (Y n θ)) x) :
    ProbabilityLimit μ (fun n ω => g n (X n ω)) x := by
  intro ε hε
  apply squeeze_zero (fun n => measureReal_nonneg) _
    (show Tendsto (fun n => (ν n).real {θ | ε ≤ dist (g n (Y n θ)) x} +
      (μ n).real (G n)ᶜ) atTop (𝓝 0) from by simpa using (hlim ε hε).add hbad)
  intro n
  exact restricted_map_event_bound_real (μ n) (ν n) (X n) (Y n)
    (hX n) (hY n) (G n) (H n) (hG n) (hlaw n)
    {z | ε ≤ dist (g n z) x}
    (measurableSet_le measurable_const
      ((continuous_id.dist continuous_const).measurable.comp (hg n)))

/-- Equality of the restricted whole-array laws transfers each PL(2) row
statistic. Equality of separate row marginals would not suffice here. -/
theorem pseudoLipschitzTwoRowLimit_of_restricted_map_eq {Ω Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (X : (n : ℕ) → Ω n → D n → E) (Y : (n : ℕ) → Θ n → D n → E)
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hY : ∀ n i, Measurable (fun θ => Y n θ i))
    (G : (n : ℕ) → Set (Ω n)) (H : (n : ℕ) → Set (Θ n))
    (hG : ∀ n, MeasurableSet (G n))
    (hlaw : ∀ n, ((μ n).restrict (G n)).map (X n) =
      ((ν n).restrict (H n)).map (Y n))
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0))
    (ρ : Measure E) (hrow : PseudoLipschitzTwoRowLimit ν Y ρ) :
    PseudoLipschitzTwoRowLimit μ X ρ := by
  intro f L hf
  apply probabilityLimit_of_restricted_map_eq μ ν X Y
    (fun n => measurable_pi_lambda _ (hX n))
    (fun n => measurable_pi_lambda _ (hY n)) G H hG hlaw hbad
    (fun n rows => finiteRowAverage (fun i => f (rows i))) _ (∫ x, f x ∂ρ) (hrow f L hf)
  intro n
  unfold finiteRowAverage
  exact (Finset.measurable_sum _ (fun i _ =>
    hf.continuous.measurable.comp (measurable_pi_apply i))).const_mul _

end AmpLean
