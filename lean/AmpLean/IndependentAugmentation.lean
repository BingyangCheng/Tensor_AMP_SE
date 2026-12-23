import AmpLean.GaussianDitherRows

/-! Adjoining independent randomness to the full static object preserves its
independence from the tensor. No independence among the static coordinates is
assumed; the statement concerns the joint augmented object. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

theorem indepFun_adjoin_independent {Ω E F Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (χ : Measure Z) [IsProbabilityMeasure χ]
    (f : Ω → E) (g : Ω → F) (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g μ) :
    IndepFun (fun z : Ω × Z => (f z.1,z.2)) (fun z => g z.1) (μ.prod χ) := by
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (μ.map g) := isProbabilityMeasure_map hg.aemeasurable
  have hpair : MeasurePreserving (fun ω => (f ω,g ω)) μ ((μ.map f).prod (μ.map g)) :=
    ⟨hf.prodMk hg, (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind⟩
  have hfull := ((measurePreserving_swap_last_two (μ.map f) (μ.map g) χ).comp
    (hpair.prod (MeasurePreserving.id χ))).map_eq
  have hleft : (μ.prod χ).map (fun z : Ω × Z => (f z.1,z.2)) = (μ.map f).prod χ := by
    simpa only [Measure.map_id, Prod.map_apply, id_eq] using
      (Measure.map_prod_map μ χ hf measurable_id).symm
  have hright : (μ.prod χ).map (fun z : Ω × Z => g z.1) = μ.map g := by
    change (μ.prod χ).map (g ∘ Prod.fst) = _
    rw [← Measure.map_map hg measurable_fst]
    simp only [Measure.map_fst_prod, measure_univ, one_smul]
  apply (indepFun_iff_map_prod_eq_prod_map_map
    ((hf.comp measurable_fst).prodMk measurable_snd).aemeasurable
    (hg.comp measurable_fst).aemeasurable).mpr
  simp only [Function.comp_apply]
  change (μ.prod χ).map (g ∘ Prod.fst) = μ.map g at hright
  rw [hleft, hright]
  exact hfull

end AmpLean
