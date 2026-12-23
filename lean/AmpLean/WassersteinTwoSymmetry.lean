import AmpLean.QuadraticCouplings

/-! Swapping the two marginals of an actual probability coupling preserves
its quadratic cost. No optimal plan is required for symmetry of primal W2. -/

open MeasureTheory

namespace AmpLean

section Symmetry
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ ν : SecondMomentLaw E)

noncomputable def LawCoupling.swap (q : LawCoupling μ ν) : LawCoupling ν μ where
  measure := q.measure.map Prod.swap
  probability := isProbabilityMeasure_map measurable_swap.aemeasurable
  fst_map := by
    rw [Measure.map_map measurable_fst measurable_swap]
    exact q.snd_map
  snd_map := by
    rw [Measure.map_map measurable_snd measurable_swap]
    exact q.fst_map

theorem LawCoupling.swap_cost (q : LawCoupling μ ν) :
    quadraticCouplingCost ν μ (q.swap μ ν) = quadraticCouplingCost μ ν q := by
  change (∫ z : E × E, ‖z.1-z.2‖^2 ∂q.measure.map Prod.swap) = _
  have hm : Measurable (fun z : E × E => ‖z.1-z.2‖^2) := by fun_prop
  rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
  simp only [Prod.swap, norm_sub_rev, quadraticCouplingCost]

theorem wassersteinTwoSq_comm : wassersteinTwoSq μ ν = wassersteinTwoSq ν μ := by
  have h (μ ν : SecondMomentLaw E) : wassersteinTwoSq μ ν ≤ wassersteinTwoSq ν μ := by
    apply le_csInf (s := Set.range (quadraticCouplingCost ν μ))
      ⟨_,⟨independentLawCoupling ν μ,rfl⟩⟩
    rintro _ ⟨q,rfl⟩
    exact (wassersteinTwoSq_le_cost μ ν (q.swap ν μ)).trans_eq (q.swap_cost ν μ)
  exact le_antisymm (h μ ν) (h ν μ)

theorem wassersteinTwo_comm : wassersteinTwo μ ν = wassersteinTwo ν μ := by
  unfold wassersteinTwo
  rw [wassersteinTwoSq_comm]

end Symmetry
end AmpLean
