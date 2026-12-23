import AmpLean.FiniteMassCoupling
import AmpLean.FiniteSoftQuantization
import AmpLean.WassersteinTwoSymmetry

/-! Compare two second-moment laws through one finite soft quantizer.
The bound uses two actual quantization costs and finitely many weight
integrals, quantities directly controlled by empirical PL(2) row laws. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1800000

theorem FiniteSoftQuantizer.wassersteinTwoSq_bound {E I : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E] [Fintype I]
    (q : FiniteSoftQuantizer E I) (μ ν : SecondMomentLaw E)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ i j, ‖q.center i-q.center j‖^2 ≤ B) :
    wassersteinTwoSq μ ν ≤ 4*((∫ x, q.cost x ∂μ.measure)+(∫ x, q.cost x ∂ν.measure)+
      B*∑ i, |q.mass μ i-q.mass ν i|) := by
  classical
  have h1 := wassersteinTwoSq_weighted_triangle μ (q.law μ) ν 1 zero_lt_one
  have h2 := wassersteinTwoSq_weighted_triangle (q.law μ) (q.law ν) ν 1 zero_lt_one
  norm_num only [inv_one, one_add_one_eq_two] at h1 h2
  have hcostμ := q.wassersteinTwoSq_le_cost μ
  have hcostν := q.wassersteinTwoSq_le_cost ν
  rw [wassersteinTwoSq_comm (q.law ν) ν] at h2
  have hm := finiteAtomic_wassersteinTwoSq_le_l1 (q.mass μ) (q.mass ν)
    (q.mass_nonneg μ) (q.mass_nonneg ν) (q.mass_sum μ) (q.mass_sum ν) q.center B hB hdiam
  change wassersteinTwoSq (q.law μ) (q.law ν) ≤ _ at hm
  have hnonneg : 0 ≤ ∫ x, q.cost x ∂μ.measure := integral_nonneg q.cost_nonneg
  linarith

theorem finite_center_squared_diameter_bound {E I : Type*} [NormedAddCommGroup E]
    [Fintype I] (z : I → E) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, ‖z i-z j‖^2 ≤ B := by
  classical
  refine ⟨∑ i, ∑ j, ‖z i-z j‖^2, Finset.sum_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)), ?_⟩
  intro i j
  apply (Finset.single_le_sum (fun k _ => sq_nonneg (‖z i-z k‖)) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (‖z k-z l‖)))
    (Finset.mem_univ i)

end AmpLean
