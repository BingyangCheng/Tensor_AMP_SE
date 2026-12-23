import AmpLean.FiniteAtomicLaws
import AmpLean.LipschitzRowTransport

/-! A finite measurable partition of unity gives an actual probability
coupling to the law on its centers. Its cost is exactly the integrated
weighted squared quantization error. No hard cell boundaries are used. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AmpLean
set_option maxHeartbeats 1800000

structure FiniteSoftQuantizer (E I : Type*) [MeasurableSpace E] [Fintype I] where
  center : I → E
  weight : I → E → ℝ
  measurable_weight : ∀ i, Measurable (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  sum_one : ∀ x, ∑ i, weight i x = 1

section Quantizer
variable {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] (q : FiniteSoftQuantizer E I) (μ : SecondMomentLaw E)

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem FiniteSoftQuantizer.weight_le_one (i : I) (x : E) : q.weight i x ≤ 1 := by
  rw [← q.sum_one x]
  exact Finset.single_le_sum (fun j _ => q.nonneg j x) (Finset.mem_univ i)

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.integrable_weight (i : I) : Integrable (q.weight i) μ.measure := by
  apply (integrable_const (1 : ℝ)).mono' (q.measurable_weight i).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (q.nonneg i x)] using q.weight_le_one i x)

noncomputable def FiniteSoftQuantizer.mass (i : I) : ℝ := ∫ x, q.weight i x ∂μ.measure

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.mass_nonneg (i : I) : 0 ≤ q.mass μ i :=
  integral_nonneg (q.nonneg i)

theorem FiniteSoftQuantizer.mass_sum : ∑ i, q.mass μ i = 1 := by
  unfold FiniteSoftQuantizer.mass
  rw [← integral_finset_sum _ (fun i _ => q.integrable_weight μ i)]
  simp only [q.sum_one, integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]

noncomputable def FiniteSoftQuantizer.law : SecondMomentLaw E :=
  finiteAtomicLaw (q.mass μ) q.center (q.mass_nonneg μ) (q.mass_sum μ)

noncomputable def FiniteSoftQuantizer.density (i : I) : Measure E :=
  μ.measure.withDensity (fun x => ENNReal.ofReal (q.weight i x))

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.density_sum : ∑ i, q.density μ i = μ.measure := by
  ext s hs
  simp only [Measure.finset_sum_apply, hs, FiniteSoftQuantizer.density, withDensity_apply _ hs]
  rw [← lintegral_finset_sum _ (fun i _ => (q.measurable_weight i).ennreal_ofReal)]
  simp only [← ENNReal.ofReal_sum_of_nonneg (fun i _ => q.nonneg i _), q.sum_one,
    ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply, hs, Set.univ_inter]
  exact Measure.restrict_apply_univ s

theorem FiniteSoftQuantizer.density_univ (i : I) :
    q.density μ i Set.univ = ENNReal.ofReal (q.mass μ i) := by
  rw [FiniteSoftQuantizer.density, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (q.integrable_weight μ i)
    (Filter.Eventually.of_forall (q.nonneg i))).symm

noncomputable def FiniteSoftQuantizer.joint : Measure (E × E) :=
  ∑ i, (q.density μ i).map (fun x => (x,q.center i))

theorem FiniteSoftQuantizer.joint_fst : (q.joint μ).map Prod.fst = μ.measure := by
  calc
    _ = Measure.mapₗ Prod.fst (∑ i, (q.density μ i).map (fun x => (x,q.center i))) :=
      (Measure.mapₗ_apply_of_measurable measurable_fst _).symm
    _ = ∑ i, ((q.density μ i).map (fun x => (x,q.center i))).map Prod.fst := by
      rw [map_sum]; simp only [Measure.mapₗ_apply_of_measurable measurable_fst]
    _ = ∑ i, q.density μ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Measure.map_map measurable_fst
        (show Measurable (fun x : E => (x,q.center i)) from measurable_id.prodMk measurable_const)]
      exact Measure.map_id
    _ = _ := q.density_sum μ

theorem FiniteSoftQuantizer.joint_snd : (q.joint μ).map Prod.snd = (q.law μ).measure := by
  calc
    _ = Measure.mapₗ Prod.snd (∑ i, (q.density μ i).map (fun x => (x,q.center i))) :=
      (Measure.mapₗ_apply_of_measurable measurable_snd _).symm
    _ = ∑ i, ((q.density μ i).map (fun x => (x,q.center i))).map Prod.snd := by
      rw [map_sum]; simp only [Measure.mapₗ_apply_of_measurable measurable_snd]
    _ = finiteAtomicMeasure (q.mass μ) q.center := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Measure.map_map measurable_snd
        (show Measurable (fun x : E => (x,q.center i)) from measurable_id.prodMk measurable_const)]
      simp only [Function.comp_def, Measure.map_const, q.density_univ μ i]
    _ = _ := rfl

noncomputable def FiniteSoftQuantizer.coupling : LawCoupling μ (q.law μ) where
  measure := q.joint μ
  probability := ⟨by
    have h := congrArg (fun ρ : Measure E => ρ Set.univ) (q.joint_fst μ)
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h⟩
  fst_map := q.joint_fst μ
  snd_map := q.joint_snd μ

noncomputable def FiniteSoftQuantizer.cost (x : E) : ℝ :=
  ∑ i, q.weight i x * ‖x-q.center i‖^2

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.cost_nonneg (x : E) : 0 ≤ q.cost x :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (q.nonneg i x) (sq_nonneg _))

variable [SecondCountableTopology E]

theorem FiniteSoftQuantizer.coupling_cost :
    quadraticCouplingCost μ (q.law μ) (q.coupling μ) = ∫ x, q.cost x ∂μ.measure := by
  let f := fun z : E × E => ‖z.1-z.2‖^2
  have hm : Measurable f := by fun_prop
  have hi : ∀ i, Integrable f ((q.density μ i).map (fun x => (x,q.center i))) :=
    fun i => integrable_finset_sum_measure.mp
      ((q.coupling μ).quadratic_cost_integrable μ (q.law μ)) i (Finset.mem_univ i)
  have hid (i : I) : Integrable (fun x => ‖x-q.center i‖^2) (q.density μ i) :=
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mp (hi i)
  have hiw (i : I) : Integrable (fun x => q.weight i x*‖x-q.center i‖^2) μ.measure := by
    have h := (integrable_withDensity_iff_integrable_smul'
      (q.measurable_weight i).ennreal_ofReal
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mp (hid i)
    simpa only [ENNReal.toReal_ofReal (q.nonneg i _), smul_eq_mul] using h
  change (∫ z, f z ∂q.joint μ) = _
  rw [FiniteSoftQuantizer.joint, integral_finset_sum_measure (fun i _ => hi i)]
  have hterm (i : I) : (∫ z, f z ∂(q.density μ i).map (fun x => (x,q.center i))) =
      ∫ x, q.weight i x*‖x-q.center i‖^2 ∂μ.measure := by
    rw [integral_map (show Measurable (fun x : E => (x,q.center i)) from
      measurable_id.prodMk measurable_const).aemeasurable hm.aestronglyMeasurable]
    change (∫ x, ‖x-q.center i‖^2 ∂μ.measure.withDensity
      (fun x => ENNReal.ofReal (q.weight i x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (q.measurable_weight i).ennreal_ofReal
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (q.nonneg i _), smul_eq_mul]
  simp only [hterm]
  exact (integral_finset_sum _ (fun i _ => hiw i)).symm

theorem FiniteSoftQuantizer.wassersteinTwoSq_le_cost :
    wassersteinTwoSq μ (q.law μ) ≤ ∫ x, q.cost x ∂μ.measure :=
  (AmpLean.wassersteinTwoSq_le_cost μ (q.law μ) (q.coupling μ)).trans_eq (q.coupling_cost μ)

end Quantizer
end AmpLean
