import AmpLean.WassersteinTwoTests

/-! Gluing probability couplings along their common marginal. Disintegration
constructs a genuine three-coordinate probability law; its two adjacent
marginals are the supplied couplings. The squared transport triangle bound
below needs neither an optimal coupling nor a nondegenerate covariance. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AmpLean
set_option maxHeartbeats 1400000

theorem measure_map_compProd_comap {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure A) [SFinite P] (K : Kernel B C) [IsSFiniteKernel K]
    (f : A → B) (hf : Measurable f) :
    (P ⊗ₘ K.comap f hf).map (fun z => (f z.1, z.2)) = (P.map f) ⊗ₘ K := by
  have hm : Measurable (fun z : A × C => (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

section Gluing
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    (μ ν ρ : SecondMomentLaw E)
    (xy : LawCoupling μ ν) (yz : LawCoupling ν ρ)

noncomputable def LawCoupling.glueMeasure : Measure ((E × E) × E) :=
  xy.measure ⊗ₘ yz.measure.condKernel.comap Prod.snd measurable_snd

theorem LawCoupling.glueMeasure_probability :
    IsProbabilityMeasure (xy.glueMeasure μ ν ρ yz) := by
  dsimp [LawCoupling.glueMeasure]
  infer_instance

attribute [instance] LawCoupling.glueMeasure_probability

theorem LawCoupling.glueMeasure_fst :
    (xy.glueMeasure μ ν ρ yz).map Prod.fst = xy.measure := by
  exact Measure.fst_compProd _ _

theorem LawCoupling.glueMeasure_right :
    (xy.glueMeasure μ ν ρ yz).map (fun z => (z.1.2, z.2)) = yz.measure := by
  rw [LawCoupling.glueMeasure, measure_map_compProd_comap, xy.snd_map]
  have hfst : yz.measure.fst = ν.measure := yz.fst_map
  rw [← hfst]
  exact Measure.disintegrate _ _

noncomputable def LawCoupling.glue : LawCoupling μ ρ where
  measure := (xy.glueMeasure μ ν ρ yz).map (fun z => (z.1.1, z.2))
  probability := isProbabilityMeasure_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable
  fst_map := by
    rw [Measure.map_map measurable_fst (measurable_fst.fst.prodMk measurable_snd)]
    change (xy.glueMeasure μ ν ρ yz).map (Prod.fst ∘ Prod.fst) = μ.measure
    rw [← Measure.map_map measurable_fst measurable_fst, xy.glueMeasure_fst μ ν ρ yz, xy.fst_map]
  snd_map := by
    rw [Measure.map_map measurable_snd (measurable_fst.fst.prodMk measurable_snd)]
    change (xy.glueMeasure μ ν ρ yz).map
      (Prod.snd ∘ (fun z : (E × E) × E => (z.1.2, z.2))) = ρ.measure
    rw [← Measure.map_map measurable_snd (measurable_fst.snd.prodMk measurable_snd),
      xy.glueMeasure_right μ ν ρ yz, yz.snd_map]

end Gluing

theorem norm_sub_sq_triangle_bound {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x-z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖y-z‖^2 := by
  have h : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    calc
      _ = ‖(x-y) + (y-z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hs := (sq_le_sq₀ (norm_nonneg (x-z))
    (add_nonneg (norm_nonneg (x-y)) (norm_nonneg (y-z)))).mpr h
  nlinarith [sq_nonneg (‖x-y‖ - ‖y-z‖)]

section Costs
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (μ ν ρ : SecondMomentLaw E)

theorem LawCoupling.glue_cost_le (xy : LawCoupling μ ν) (yz : LawCoupling ν ρ) :
    quadraticCouplingCost μ ρ (xy.glue μ ν ρ yz) ≤
      2 * quadraticCouplingCost μ ν xy + 2 * quadraticCouplingCost ν ρ yz := by
  let P := xy.glueMeasure μ ν ρ yz
  have hm : Measurable (fun z : E × E => ‖z.1-z.2‖^2) := by fun_prop
  have hm3 : Measurable (fun z : (E × E) × E => ‖z.1.1-z.2‖^2) := by fun_prop
  have hxy : MeasurePreserving (Prod.fst : (E × E) × E → E × E) P xy.measure :=
    ⟨measurable_fst, xy.glueMeasure_fst μ ν ρ yz⟩
  have hyz : MeasurePreserving (fun z : (E × E) × E => (z.1.2,z.2)) P yz.measure :=
    ⟨measurable_fst.snd.prodMk measurable_snd, xy.glueMeasure_right μ ν ρ yz⟩
  have hi1 := xy.quadratic_cost_integrable μ ν
  have hi2 := yz.quadratic_cost_integrable ν ρ
  have h1 : Integrable (fun z : (E × E) × E => ‖z.1.1-z.1.2‖^2) P :=
    (hxy.integrable_comp hi1.aestronglyMeasurable).mpr hi1
  have h2 : Integrable (fun z : (E × E) × E => ‖z.1.2-z.2‖^2) P :=
    (hyz.integrable_comp hi2.aestronglyMeasurable).mpr hi2
  have hb : Integrable (fun z : (E × E) × E =>
      2 * ‖z.1.1-z.1.2‖^2 + 2 * ‖z.1.2-z.2‖^2) P :=
    (h1.const_mul 2).add (h2.const_mul 2)
  have hc : Integrable (fun z : (E × E) × E => ‖z.1.1-z.2‖^2) P := by
    apply hb.mono' hm3.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖z.1.1-z.2‖))]
        using norm_sub_sq_triangle_bound z.1.1 z.1.2 z.2)
  have he1 : (∫ z : (E × E) × E, ‖z.1.1-z.1.2‖^2 ∂P) = quadraticCouplingCost μ ν xy := by
    have h := integral_map (μ := P) measurable_fst.aemeasurable hm.aestronglyMeasurable
    rw [hxy.map_eq] at h
    exact h.symm
  have he2 : (∫ z : (E × E) × E, ‖z.1.2-z.2‖^2 ∂P) = quadraticCouplingCost ν ρ yz := by
    have h := integral_map (μ := P) hyz.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hyz.map_eq] at h
    exact h.symm
  calc
    _ = ∫ z : (E × E) × E, ‖z.1.1-z.2‖^2 ∂P := by
      rw [quadraticCouplingCost, LawCoupling.glue,
        integral_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable hm.aestronglyMeasurable]
    _ ≤ ∫ z : (E × E) × E, 2 * ‖z.1.1-z.1.2‖^2 + 2 * ‖z.1.2-z.2‖^2 ∂P :=
      integral_mono hc hb (fun z => norm_sub_sq_triangle_bound z.1.1 z.1.2 z.2)
    _ = _ := by
      rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
        integral_const_mul, he1, he2]

theorem wassersteinTwoSq_triangle_bound :
    wassersteinTwoSq μ ρ ≤ 2 * wassersteinTwoSq μ ν + 2 * wassersteinTwoSq ν ρ := by
  have h (xy : LawCoupling μ ν) :
      wassersteinTwoSq μ ρ ≤ 2 * quadraticCouplingCost μ ν xy + 2 * wassersteinTwoSq ν ρ := by
    apply quadraticCouplingCost_affine_inf ν ρ _ _ _ (by norm_num)
    intro yz
    exact (wassersteinTwoSq_le_cost μ ρ (xy.glue μ ν ρ yz)).trans (xy.glue_cost_le μ ν ρ yz)
  have hh := quadraticCouplingCost_affine_inf μ ν (wassersteinTwoSq μ ρ)
    (2 * wassersteinTwoSq ν ρ) 2 (by norm_num) (fun xy => by simpa only [add_comm] using h xy)
  simpa only [add_comm] using hh

end Costs
end AmpLean
