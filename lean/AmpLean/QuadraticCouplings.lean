import AmpLean.PseudoLipschitzRowLimit

/-! Finite-second-moment probability laws and their quadratic transport cost.
The infimum is over all probability couplings. Every such coupling has finite
quadratic cost; hence the real-valued infimum is the usual primal W2-squared
formula on P2. No optimal coupling or measurable optimal selector is assumed. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1200000

structure SecondMomentLaw (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] where
  measure : Measure E
  probability : IsProbabilityMeasure measure
  secondMoment : Integrable (fun x : E => ‖x‖^2) measure

attribute [instance] SecondMomentLaw.probability

structure LawCoupling {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : SecondMomentLaw E) where
  measure : Measure (E × E)
  probability : IsProbabilityMeasure measure
  fst_map : measure.map Prod.fst = μ.measure
  snd_map : measure.map Prod.snd = ν.measure

attribute [instance] LawCoupling.probability

section Couplings
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : SecondMomentLaw E)

noncomputable def independentLawCoupling : LawCoupling μ ν where
  measure := μ.measure.prod ν.measure
  probability := inferInstance
  fst_map := by simp
  snd_map := by simp

theorem LawCoupling.fst_preserving (coupling : LawCoupling μ ν) :
    MeasurePreserving (Prod.fst : E × E → E) coupling.measure μ.measure :=
  ⟨measurable_fst, coupling.fst_map⟩

theorem LawCoupling.snd_preserving (coupling : LawCoupling μ ν) :
    MeasurePreserving (Prod.snd : E × E → E) coupling.measure ν.measure :=
  ⟨measurable_snd, coupling.snd_map⟩

theorem LawCoupling.quadratic_cost_integrable [BorelSpace E] [SecondCountableTopology E]
    (coupling : LawCoupling μ ν) :
    Integrable (fun z : E × E => ‖z.1-z.2‖^2) coupling.measure := by
  have hx : MemLp (fun z : E × E => z.1) 2 coupling.measure :=
    ((memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
      μ.secondMoment).comp_measurePreserving (coupling.fst_preserving μ ν)
  have hy : MemLp (fun z : E × E => z.2) 2 coupling.measure :=
    ((memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
      ν.secondMoment).comp_measurePreserving (coupling.snd_preserving μ ν)
  exact (memLp_two_iff_integrable_sq_norm (hx.sub hy).aestronglyMeasurable).mp (hx.sub hy)

theorem LawCoupling.integral_fst (coupling : LawCoupling μ ν) (f : E → ℝ) (hf : Measurable f) :
    (∫ z, f z.1 ∂coupling.measure) = ∫ x, f x ∂μ.measure := by
  have h := integral_map (μ := coupling.measure) measurable_fst.aemeasurable hf.aestronglyMeasurable
  simpa only [coupling.fst_map] using h.symm

theorem LawCoupling.integral_snd (coupling : LawCoupling μ ν) (f : E → ℝ) (hf : Measurable f) :
    (∫ z, f z.2 ∂coupling.measure) = ∫ x, f x ∂ν.measure := by
  have h := integral_map (μ := coupling.measure) measurable_snd.aemeasurable hf.aestronglyMeasurable
  simpa only [coupling.snd_map] using h.symm

noncomputable def quadraticCouplingCost (coupling : LawCoupling μ ν) : ℝ :=
  ∫ z, ‖z.1-z.2‖^2 ∂coupling.measure

theorem quadraticCouplingCost_nonneg (coupling : LawCoupling μ ν) :
    0 ≤ quadraticCouplingCost μ ν coupling := integral_nonneg (fun _ => sq_nonneg _)

noncomputable def wassersteinTwoSq : ℝ :=
  sInf (Set.range (quadraticCouplingCost μ ν))

noncomputable def wassersteinTwo : ℝ := Real.sqrt (wassersteinTwoSq μ ν)

theorem wassersteinTwoSq_nonneg : 0 ≤ wassersteinTwoSq μ ν := by
  apply le_csInf (s := Set.range (quadraticCouplingCost μ ν))
    ⟨quadraticCouplingCost μ ν (independentLawCoupling μ ν),
    ⟨independentLawCoupling μ ν, rfl⟩⟩
  rintro _ ⟨coupling,rfl⟩
  exact quadraticCouplingCost_nonneg μ ν coupling

theorem wassersteinTwoSq_le_cost (coupling : LawCoupling μ ν) :
    wassersteinTwoSq μ ν ≤ quadraticCouplingCost μ ν coupling := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨q,hq⟩ => hq ▸ quadraticCouplingCost_nonneg μ ν q⟩
  · exact ⟨coupling,rfl⟩

theorem wassersteinTwo_sq : (wassersteinTwo μ ν)^2 = wassersteinTwoSq μ ν :=
  Real.sq_sqrt (wassersteinTwoSq_nonneg μ ν)

end Couplings
end AmpLean
