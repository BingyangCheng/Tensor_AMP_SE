import AmpLean.WassersteinTwoTests

/-! Empirical probability laws of nonempty finite row arrays. Their integrals
are exactly the normalized row averages used by the source SE. Quadratic
Wasserstein convergence in probability therefore supplies the PL(2) input. -/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace AmpLean
set_option maxHeartbeats 1000000

section Empirical
variable {I E : Type*} [Fintype I] [Nonempty I] [MeasurableSpace E]
    (H : I → E)

noncomputable def empiricalRowMeasure : Measure E :=
  (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (H i)

theorem empiricalRowMeasure_probability : IsProbabilityMeasure (empiricalRowMeasure H) := by
  constructor
  simp [empiricalRowMeasure, Measure.smul_apply, Measure.finset_sum_apply,
    Fintype.card_ne_zero]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

attribute [instance] empiricalRowMeasure_probability

theorem empiricalRowMeasure_integrable [MeasurableSingletonClass E] (f : E → ℝ) :
    Integrable f (empiricalRowMeasure H) := by
  apply Integrable.smul_measure
  · exact integrable_finset_sum_measure.mpr (fun _ _ => integrable_dirac)
  · simp [Fintype.card_ne_zero]

omit [Nonempty I] in
theorem empiricalRowMeasure_integral [MeasurableSingletonClass E] (f : E → ℝ) :
    (∫ x, f x ∂empiricalRowMeasure H) = finiteRowAverage (fun i => f (H i)) := by
  rw [empiricalRowMeasure, integral_smul_measure,
    integral_finset_sum_measure (fun _ _ => integrable_dirac)]
  simp [finiteRowAverage]

end Empirical

noncomputable def empiricalSecondMomentLaw {I E : Type*}
    [Fintype I] [Nonempty I] [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (H : I → E) : SecondMomentLaw E where
  measure := empiricalRowMeasure H
  probability := inferInstance
  secondMoment := empiricalRowMeasure_integrable H _

theorem empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (H : (n : ℕ) → Ω n → I n → E) (ν : SecondMomentLaw E)
    (hw : ProbabilityLimit P
      (fun n ω => wassersteinTwo (empiricalSecondMomentLaw (H n ω)) ν) 0) :
    PseudoLipschitzTwoRowLimit P H ν.measure := by
  intro f L hf
  have h := wassersteinTwo_probabilityLimit_tests P
    (fun n ω => empiricalSecondMomentLaw (H n ω)) ν hw f L hf
  simpa only [empiricalSecondMomentLaw, empiricalRowMeasure_integral] using h

end AmpLean
