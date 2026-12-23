import AmpLean.WeightedTransportTriangle

/-! Finite atomic probability laws and explicit matrix couplings. The
weights are real, nonnegative, and sum to one. Repeated atom locations
are allowed; the row and column sums determine the actual marginals. -/

open MeasureTheory
open scoped ENNReal

namespace AmpLean
set_option maxHeartbeats 1600000

section Measures
variable {I E : Type*} [Fintype I] [MeasurableSpace E]
    (a : I → ℝ) (z : I → E)

noncomputable def finiteAtomicMeasure : Measure E :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i)

theorem finiteAtomicMeasure_probability (ha : ∀ i, 0 ≤ a i) (hsa : ∑ i, a i = 1) :
    IsProbabilityMeasure (finiteAtomicMeasure a z) := by
  constructor
  simp only [finiteAtomicMeasure, Measure.finset_sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), hsa, ENNReal.ofReal_one]

theorem finiteAtomicMeasure_integrable [MeasurableSingletonClass E] (f : E → ℝ) :
    Integrable f (finiteAtomicMeasure a z) :=
  integrable_finset_sum_measure.mpr (fun _ _ =>
    integrable_dirac.smul_measure ENNReal.ofReal_ne_top)

theorem finiteAtomicMeasure_integral [MeasurableSingletonClass E]
    (ha : ∀ i, 0 ≤ a i) (f : E → ℝ) :
    (∫ x, f x ∂finiteAtomicMeasure a z) = ∑ i, a i * f (z i) := by
  rw [finiteAtomicMeasure, integral_finset_sum_measure
    (fun i _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha _), smul_eq_mul]

theorem finiteAtomicMeasure_map {F : Type*} [MeasurableSpace F]
    (g : E → F) (hg : Measurable g) :
    (finiteAtomicMeasure a z).map g = finiteAtomicMeasure a (fun i => g (z i)) := by
  calc
    _ = Measure.mapₗ g (∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i)) :=
      (Measure.mapₗ_apply_of_measurable hg _).symm
    _ = ∑ i, ENNReal.ofReal (a i) • (Measure.dirac (z i)).map g := by
      rw [map_sum]
      simp only [map_smul]
      simp only [Measure.mapₗ_apply_of_measurable hg]
    _ = _ := by simp only [Measure.map_dirac hg]; rfl

end Measures

noncomputable def finiteAtomicLaw {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (a : I → ℝ) (z : I → E) (ha : ∀ i, 0 ≤ a i) (hsa : ∑ i, a i = 1) :
    SecondMomentLaw E where
  measure := finiteAtomicMeasure a z
  probability := finiteAtomicMeasure_probability a z ha hsa
  secondMoment := finiteAtomicMeasure_integrable a z _

theorem finiteAtomicMeasure_prod_fst {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (c : I → J → ℝ) (hc : ∀ i j, 0 ≤ c i j) (z : I → E) :
    finiteAtomicMeasure (fun ij : I × J => c ij.1 ij.2) (fun ij => z ij.1) =
      finiteAtomicMeasure (fun i => ∑ j, c i j) z := by
  simp only [finiteAtomicMeasure, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hc i j), Finset.sum_smul]

theorem finiteAtomicMeasure_prod_snd {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (c : I → J → ℝ) (hc : ∀ i j, 0 ≤ c i j) (z : J → E) :
    finiteAtomicMeasure (fun ij : I × J => c ij.1 ij.2) (fun ij => z ij.2) =
      finiteAtomicMeasure (fun j => ∑ i, c i j) z := by
  simp only [finiteAtomicMeasure, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i j), Finset.sum_smul]

section Coupling
variable {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (a : I → ℝ) (b : J → ℝ) (x : I → E) (y : J → E)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsa : ∑ i, a i = 1) (hsb : ∑ j, b j = 1)
    (c : I → J → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, ∑ j, c i j = a i) (hcol : ∀ j, ∑ i, c i j = b j)

noncomputable def finiteAtomicCoupling :
    LawCoupling (finiteAtomicLaw a x ha hsa) (finiteAtomicLaw b y hb hsb) where
  measure := finiteAtomicMeasure (fun ij : I × J => c ij.1 ij.2) (fun ij => (x ij.1,y ij.2))
  probability := finiteAtomicMeasure_probability _ _ (fun ij => hc ij.1 ij.2)
    (by simp only [Fintype.sum_prod_type, hrow, hsa])
  fst_map := by rw [finiteAtomicMeasure_map _ _ Prod.fst measurable_fst,
      finiteAtomicMeasure_prod_fst c hc]; simp only [hrow]; rfl
  snd_map := by rw [finiteAtomicMeasure_map _ _ Prod.snd measurable_snd,
      finiteAtomicMeasure_prod_snd c hc]; simp only [hcol]; rfl

theorem finiteAtomicCoupling_cost :
    quadraticCouplingCost _ _ (finiteAtomicCoupling a b x y ha hb hsa hsb c hc hrow hcol) =
      ∑ i, ∑ j, c i j * ‖x i-y j‖^2 := by
  change (∫ z : E × E, ‖z.1-z.2‖^2 ∂finiteAtomicMeasure
    (fun ij : I × J => c ij.1 ij.2) (fun ij => (x ij.1,y ij.2))) = _
  rw [finiteAtomicMeasure_integral (fun ij : I × J => c ij.1 ij.2)
    (fun ij => (x ij.1,y ij.2)) (fun ij => hc ij.1 ij.2) (fun z : E × E => ‖z.1-z.2‖^2)]
  exact Fintype.sum_prod_type _

end Coupling
end AmpLean
