import AmpLean.FiniteSoftQuantization
import AmpLean.LipschitzProductMoments

/-! A soft quantizer with Lipschitz weights has a PL(2) cost in a real
inner-product space. Cancellation of the leading quadratic coefficient
keeps second moments sufficient even though the weights depend on x. -/

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace AmpLean
set_option maxHeartbeats 1600000

theorem PseudoLipschitzTwoWith.add {E : Type*} [SeminormedAddCommGroup E]
    {L K : ℝ≥0} {f g : E → ℝ} (hf : PseudoLipschitzTwoWith L f)
    (hg : PseudoLipschitzTwoWith K g) :
    PseudoLipschitzTwoWith (L+K) (fun x => f x+g x) := by
  intro x y
  calc
    _ = |(f x-f y)+(g x-g y)| := by congr 1; ring
    _ ≤ |f x-f y|+|g x-g y| := abs_add _ _
    _ ≤ _ := add_le_add (hf x y) (hg x y)
    _ = _ := by simp only [NNReal.coe_add]; ring

theorem pseudoLipschitzTwo_finite_sum {E I : Type*} [SeminormedAddCommGroup E]
    [Fintype I] (f : I → E → ℝ) (K : I → ℝ≥0)
    (hf : ∀ i, PseudoLipschitzTwoWith (K i) (f i)) :
    PseudoLipschitzTwoWith (∑ i, K i) (fun x => ∑ i, f i x) := by
  intro x y
  calc
    _ = |∑ i, (f i x-f i y)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i, |f i x-f i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (K i : ℝ)*(1+‖x‖+‖y‖)*‖x-y‖ := Finset.sum_le_sum (fun i _ => hf i x y)
    _ = _ := by simp only [← Finset.sum_mul, NNReal.coe_sum]

theorem lipschitz_shifted_norm_correction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) :
    LipschitzWith (2*‖innerSL ℝ z‖₊) (fun x => ‖z‖^2-2*⟪z,x⟫_ℝ) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have h := (innerSL ℝ z).lipschitz.dist_le_mul x y
  simp only [Real.dist_eq, innerSL_apply] at h
  have he : (‖z‖^2-2*⟪z,x⟫_ℝ)-(‖z‖^2-2*⟪z,y⟫_ℝ) =
      -2*(⟪z,x⟫_ℝ-⟪z,y⟫_ℝ) := by ring
  simp only [Real.dist_eq, he, abs_mul, abs_neg, NNReal.coe_mul, NNReal.coe_ofNat]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem FiniteSoftQuantizer.cost_expansion {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype I]
    (q : FiniteSoftQuantizer E I) (x : E) :
    q.cost x = ‖x‖^2 + ∑ i, q.weight i x*(‖q.center i‖^2-2*⟪q.center i,x⟫_ℝ) := by
  unfold FiniteSoftQuantizer.cost
  simp only [norm_sub_sq_real]
  calc
    _ = (∑ i, q.weight i x)*‖x‖^2 +
        ∑ i, q.weight i x*(‖q.center i‖^2-2*⟪q.center i,x⟫_ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_comm x (q.center i)]
      ring
    _ = _ := by rw [q.sum_one, one_mul]

theorem FiniteSoftQuantizer.cost_pseudoLipschitzTwo {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype I]
    (q : FiniteSoftQuantizer E I) (K : I → ℝ≥0)
    (hq : ∀ i, LipschitzWith (K i) (q.weight i)) :
    ∃ L, PseudoLipschitzTwoWith L q.cost := by
  classical
  have hprod (i : I) := lipschitz_product_pseudoLipschitzTwo (hq i)
    (lipschitz_shifted_norm_correction (q.center i))
  choose L hL using hprod
  have h := pseudoLipschitzTwo_norm_sq.add
    (pseudoLipschitzTwo_finite_sum _ L hL)
  refine ⟨1+∑ i, L i, ?_⟩
  simpa only [← q.cost_expansion] using h

end AmpLean
