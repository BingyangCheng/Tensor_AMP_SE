import AmpLean.FiniteSoftQuantization

/-! Lipschitz soft quantizers from finite ball covers. A new center takes
the fraction h(x) of the current mass; the existing weights receive the
remaining fraction 1-h(x). No reciprocal normalization is needed. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1800000

theorem lipschitz_product_unit_interval {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} {L K : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith K g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    LipschitzWith (L+K) (fun x => f x*g x) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have hdf := hf.dist_le_mul x y
  have hdg := hg.dist_le_mul x y
  simp only [Real.dist_eq] at hdf hdg ⊢
  calc
    _ = |f x*(g x-g y)+(f x-f y)*g y| := by congr 1; ring
    _ ≤ |f x| * |g x-g y|+|f x-f y| * |g y| := by
      simpa only [abs_mul] using abs_add (f x*(g x-g y)) ((f x-f y)*g y)
    _ ≤ 1*((K : ℝ)*dist x y)+((L : ℝ)*dist x y)*1 :=
      add_le_add (mul_le_mul (by simpa [abs_of_nonneg (hf0 x)] using hf1 x) hdg
        (abs_nonneg _) (by positivity))
        (mul_le_mul hdf (by simpa [abs_of_nonneg (hg0 y)] using hg1 y)
          (abs_nonneg _) (by positivity))
    _ = _ := by simp only [NNReal.coe_add]; ring

noncomputable def quantizationBump {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (z x : E) : ℝ := min 1 (max 0 (2-(2/δ)*‖x-z‖))

theorem quantizationBump_bounds {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (z x : E) : 0 ≤ quantizationBump δ z x ∧ quantizationBump δ z x ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem quantizationBump_lipschitz {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (z : E) : LipschitzWith ‖2/δ‖₊ (quantizationBump δ z) := by
  have h : LipschitzWith ‖2/δ‖₊ (fun x : E => 2-(2/δ)*‖x-z‖) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    have he : (2-(2/δ)*‖x-z‖)-(2-(2/δ)*‖y-z‖) =
        -(2/δ)*(‖x-z‖-‖y-z‖) := by ring
    simp only [Real.dist_eq, he, abs_mul, abs_neg, coe_nnnorm, Real.norm_eq_abs]
    have hd : |‖x-z‖-‖y-z‖| ≤ dist x y := by
      simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using abs_dist_sub_le x y z
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  exact h.const_max 0 |>.const_min 1

theorem quantizationBump_eq_one {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (hδ : 0 < δ) (z x : E) (hx : ‖x-z‖ ≤ δ/2) :
    quantizationBump δ z x = 1 := by
  have hc : 0 ≤ 2/δ := by positivity
  have hh := mul_le_mul_of_nonneg_left hx hc
  have he : (2/δ)*(δ/2) = 1 := by field_simp
  rw [he] at hh
  unfold quantizationBump
  exact min_eq_left ((by linarith : (1 : ℝ) ≤ 2-(2/δ)*‖x-z‖).trans (le_max_right _ _))

theorem quantizationBump_support {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (hδ : 0 < δ) (z x : E) (hx : quantizationBump δ z x ≠ 0) :
    ‖x-z‖ < δ := by
  by_contra h
  have hc : 0 ≤ 2/δ := by positivity
  have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h) hc
  have he : (2/δ)*δ = 2 := div_mul_cancel₀ _ (ne_of_gt hδ)
  rw [he] at hh
  apply hx
  simp only [quantizationBump, max_eq_left (by linarith : 2-(2/δ)*‖x-z‖ ≤ 0),
    min_eq_right zero_le_one]

section Construction
variable {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] (q : FiniteSoftQuantizer E I)
    (z : E) (h : E → ℝ) (hm : Measurable h)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1)

noncomputable def FiniteSoftQuantizer.addCenter : FiniteSoftQuantizer E (Option I) where
  center := Option.elim' z q.center
  weight := Option.elim' h (fun i x => (1-h x)*q.weight i x)
  measurable_weight := by intro i; cases i <;> simp only [Option.elim']; exact hm;
                           exact (measurable_const.sub hm).mul (q.measurable_weight _)
  nonneg := by intro i x; cases i with
              | none => exact h0 x
              | some i => exact mul_nonneg (sub_nonneg.mpr (h1 x)) (q.nonneg i x)
  sum_one := by
    intro x
    simp only [Fintype.sum_option, Option.elim', ← Finset.mul_sum, q.sum_one]
    ring

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.addCenter_cost (x : E) :
    (q.addCenter z h hm h0 h1).cost x = h x*‖x-z‖^2+(1-h x)*q.cost x := by
  simp only [FiniteSoftQuantizer.cost, FiniteSoftQuantizer.addCenter, Fintype.sum_option,
    Option.elim', Finset.mul_sum]
  ring

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.addCenter_lipschitz
    (K : I → ℝ≥0) (hq : ∀ i, LipschitzWith (K i) (q.weight i))
    (L : ℝ≥0) (hh : LipschitzWith L h) :
    ∀ i, ∃ M, LipschitzWith M ((q.addCenter z h hm h0 h1).weight i) := by
  intro i
  cases i with
  | none => exact ⟨L,hh⟩
  | some i =>
    have hc : LipschitzWith L (fun x => 1-h x) := by
      simpa only [zero_add] using (LipschitzWith.const (1 : ℝ)).sub hh
    exact ⟨L+K i,lipschitz_product_unit_interval hc (hq i)
      (fun x => sub_nonneg.mpr (h1 x)) (fun x => by linarith [h0 x])
      (q.nonneg i) (q.weight_le_one i)⟩

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.addCenter_cost_bound (δ : ℝ) (x : E)
    (hnear : h x ≠ 0 → ‖x-z‖^2 ≤ δ^2) (B : ℝ) (hδB : δ^2 ≤ B)
    (hcost : q.cost x ≤ B) : (q.addCenter z h hm h0 h1).cost x ≤ B := by
  rw [q.addCenter_cost]
  by_cases hz : h x=0
  · simpa only [hz, zero_mul, sub_zero, one_mul, zero_add] using hcost
  · have ht := mul_le_mul_of_nonneg_left ((hnear hz).trans hδB) (h0 x)
    have hc := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr (h1 x))
    nlinarith

end Construction
end AmpLean
