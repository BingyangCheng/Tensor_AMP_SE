import AmpLean.QuadraticCouplings

/-! A common probability-space realization gives a transport coupling, with
its exact quadratic cost. This connects existing Gaussian and pathwise L2
comparisons to the primal W2 definition without choosing an optimal plan. -/

open MeasureTheory

namespace AmpLean

section Joint
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : SecondMomentLaw E)
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → E)
    (hX : Measurable X) (hY : Measurable Y)
    (hμ : P.map X = μ.measure) (hν : P.map Y = ν.measure)

noncomputable def LawCoupling.ofMaps : LawCoupling μ ν where
  measure := P.map (fun ω => (X ω,Y ω))
  probability := isProbabilityMeasure_map (hX.prodMk hY).aemeasurable
  fst_map := by rw [Measure.map_map measurable_fst (hX.prodMk hY)]; exact hμ
  snd_map := by rw [Measure.map_map measurable_snd (hX.prodMk hY)]; exact hν

variable [BorelSpace E] [SecondCountableTopology E]

theorem LawCoupling.ofMaps_cost :
    quadraticCouplingCost μ ν (LawCoupling.ofMaps μ ν P X Y hX hY hμ hν) =
      ∫ ω, ‖X ω-Y ω‖^2 ∂P := by
  have hm : Measurable (fun z : E × E => ‖z.1-z.2‖^2) := by fun_prop
  exact integral_map (hX.prodMk hY).aemeasurable hm.aestronglyMeasurable

include hX hY hμ hν in
theorem wassersteinTwoSq_le_joint_energy : wassersteinTwoSq μ ν ≤ ∫ ω, ‖X ω-Y ω‖^2 ∂P := by
  rw [← LawCoupling.ofMaps_cost μ ν P X Y hX hY hμ hν]
  exact wassersteinTwoSq_le_cost μ ν _

end Joint
end AmpLean
