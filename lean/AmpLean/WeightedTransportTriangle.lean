import AmpLean.QuadraticCouplingGluing

/-! Weighted gluing estimates and the exact primal W2 triangle inequality.
The infima are taken over actual probability couplings; no optimal transport
plan or measurable selector is postulated. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1600000

theorem norm_sub_sq_weighted_triangle {E : Type*} [NormedAddCommGroup E]
    (x y z : E) (δ : ℝ) (hδ : 0 < δ) :
    ‖x-z‖^2 ≤ (1+δ)*‖x-y‖^2 + (1+δ⁻¹)*‖y-z‖^2 := by
  have ht : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    calc
      _ = ‖(x-y)+(y-z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  apply (mul_le_mul_left hδ).mp
  have he : δ*((1+δ)*‖x-y‖^2+(1+δ⁻¹)*‖y-z‖^2) =
      δ*(‖x-y‖+‖y-z‖)^2+(δ*‖x-y‖-‖y-z‖)^2 := by
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg (δ*‖x-y‖-‖y-z‖)]

section Costs
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (μ ν ρ : SecondMomentLaw E)

theorem LawCoupling.glue_cost_weighted (xy : LawCoupling μ ν) (yz : LawCoupling ν ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    quadraticCouplingCost μ ρ (xy.glue μ ν ρ yz) ≤
      (1+δ)*quadraticCouplingCost μ ν xy+(1+δ⁻¹)*quadraticCouplingCost ν ρ yz := by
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
      (1+δ)*‖z.1.1-z.1.2‖^2+(1+δ⁻¹)*‖z.1.2-z.2‖^2) P :=
    (h1.const_mul (1+δ)).add (h2.const_mul (1+δ⁻¹))
  have hc : Integrable (fun z : (E × E) × E => ‖z.1.1-z.2‖^2) P := by
    apply hb.mono' hm3.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖z.1.1-z.2‖))]
        using norm_sub_sq_weighted_triangle z.1.1 z.1.2 z.2 δ hδ)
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
    _ ≤ ∫ z : (E × E) × E,
        (1+δ)*‖z.1.1-z.1.2‖^2+(1+δ⁻¹)*‖z.1.2-z.2‖^2 ∂P :=
      integral_mono hc hb (fun z => norm_sub_sq_weighted_triangle z.1.1 z.1.2 z.2 δ hδ)
    _ = _ := by
      rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
        integral_const_mul, he1, he2]

theorem wassersteinTwoSq_weighted_triangle (δ : ℝ) (hδ : 0 < δ) :
    wassersteinTwoSq μ ρ ≤ (1+δ)*wassersteinTwoSq μ ν+(1+δ⁻¹)*wassersteinTwoSq ν ρ := by
  have h (xy : LawCoupling μ ν) :
      wassersteinTwoSq μ ρ ≤ (1+δ)*quadraticCouplingCost μ ν xy+(1+δ⁻¹)*wassersteinTwoSq ν ρ := by
    apply quadraticCouplingCost_affine_inf ν ρ _ _ _ (by positivity)
    intro yz
    exact (wassersteinTwoSq_le_cost μ ρ (xy.glue μ ν ρ yz)).trans
      (xy.glue_cost_weighted μ ν ρ yz δ hδ)
  have hh := quadraticCouplingCost_affine_inf μ ν (wassersteinTwoSq μ ρ)
    ((1+δ⁻¹)*wassersteinTwoSq ν ρ) (1+δ) (by positivity)
    (fun xy => by simpa only [add_comm] using h xy)
  simpa only [add_comm] using hh

theorem wassersteinTwo_triangle :
    wassersteinTwo μ ρ ≤ wassersteinTwo μ ν+wassersteinTwo ν ρ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := wassersteinTwo μ ν+ε/2
  let b := wassersteinTwo ν ρ+ε/2
  have ha : 0 < a := by dsimp [a,wassersteinTwo]; positivity
  have hb : 0 < b := by dsimp [b,wassersteinTwo]; positivity
  have h := wassersteinTwoSq_weighted_triangle μ ν ρ (b/a) (div_pos hb ha)
  rw [← wassersteinTwo_sq, ← wassersteinTwo_sq, ← wassersteinTwo_sq] at h
  have hu : 0 ≤ wassersteinTwo μ ν := Real.sqrt_nonneg _
  have hv : 0 ≤ wassersteinTwo ν ρ := Real.sqrt_nonneg _
  have hw : 0 ≤ wassersteinTwo μ ρ := Real.sqrt_nonneg _
  have h1 : (wassersteinTwo μ ν)^2 ≤ a^2 :=
    (sq_le_sq₀ hu ha.le).mpr (by dsimp [a]; linarith)
  have h2 : (wassersteinTwo ν ρ)^2 ≤ b^2 :=
    (sq_le_sq₀ hv hb.le).mpr (by dsimp [b]; linarith)
  have h3 := add_le_add
    (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+b/a by positivity))
    (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+(b/a)⁻¹ by positivity))
  have he : (1+b/a)*a^2+(1+(b/a)⁻¹)*b^2 = (a+b)^2 := by
    field_simp
    ring
  rw [he] at h3
  have hs := (sq_le_sq₀ hw (add_pos ha hb).le).mp (h.trans h3)
  dsimp [a,b] at hs
  linarith

end Costs
end AmpLean
