import AmpLean.FiniteAtomicLaws

/-! Coupling finite probability weights by retaining their common mass
on the diagonal and taking the product of the two residual masses. The
formula is total even when the residual mass vanishes. -/

namespace AmpLean
set_option maxHeartbeats 1600000

section Mass
variable {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : ∑ i, a i = 1) (hsb : ∑ i, b i = 1)

noncomputable def finiteResidualMass : ℝ := ∑ i, (a i - min (a i) (b i))

noncomputable def finiteResidualCoupling (i j : I) : ℝ :=
  (if i=j then min (a i) (b i) else 0) +
    (a i-min (a i) (b i))*(b j-min (a j) (b j))/finiteResidualMass a b

omit [DecidableEq I] in
theorem finiteResidualMass_nonneg : 0 ≤ finiteResidualMass a b :=
  Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (min_le_left (a i) (b i)))

include hsa hsb in
omit [DecidableEq I] in
theorem finiteResidualMass_eq_right :
    finiteResidualMass a b = ∑ i, (b i - min (a i) (b i)) := by
  simp only [finiteResidualMass, Finset.sum_sub_distrib, hsa, hsb]

include ha hb in
theorem finiteResidualCoupling_nonneg (i j : I) : 0 ≤ finiteResidualCoupling a b i j := by
  apply add_nonneg
  · split_ifs
    · exact le_min (ha i) (hb i)
    · exact le_refl 0
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (min_le_right _ _))) (finiteResidualMass_nonneg a b)

include hsa hsb in
theorem finiteResidualCoupling_row (i : I) : ∑ j, finiteResidualCoupling a b i j = a i := by
  have hs := finiteResidualMass_eq_right a b hsa hsb
  have hsingle : a i-min (a i) (b i) ≤ finiteResidualMass a b :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (min_le_left (a j) (b j))) (Finset.mem_univ i)
  simp only [finiteResidualCoupling, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← hs]
  have hdiag : (∑ j, if i=j then min (a i) (b i) else 0) = min (a i) (b i) := by simp
  rw [hdiag]
  by_cases hr : finiteResidualMass a b = 0
  · rw [hr, mul_zero, zero_div, add_zero]
    linarith [min_le_left (a i) (b i)]
  · rw [mul_div_cancel_right₀ _ hr]
    ring

include hsa hsb in
theorem finiteResidualCoupling_col (j : I) : ∑ i, finiteResidualCoupling a b i j = b j := by
  have hs := finiteResidualMass_eq_right a b hsa hsb
  have hsingle : b j-min (a j) (b j) ≤ finiteResidualMass a b := by
    rw [hs]
    exact Finset.single_le_sum (fun i _ => sub_nonneg.mpr (min_le_right (a i) (b i))) (Finset.mem_univ j)
  simp only [finiteResidualCoupling, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_mul]
  change _ + finiteResidualMass a b * (b j-min (a j) (b j))/finiteResidualMass a b = _
  have hdiag : (∑ i, if i=j then min (a i) (b i) else 0) = min (a j) (b j) := by simp
  rw [hdiag]
  by_cases hr : finiteResidualMass a b = 0
  · rw [hr, zero_mul, zero_div, add_zero]
    linarith [min_le_right (a j) (b j)]
  · rw [mul_div_cancel_left₀ _ hr]
    ring

omit [DecidableEq I] in
theorem finiteResidualMass_le_l1 : finiteResidualMass a b ≤ ∑ i, |a i-b i| := by
  unfold finiteResidualMass
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : a i ≤ b i
  · rw [min_eq_left h, sub_self]; exact abs_nonneg _
  · rw [min_eq_right (le_of_not_ge h)]
    exact le_abs_self _

end Mass

theorem finiteResidualCoupling_cost_le {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] (a b : I → ℝ) (hsa : ∑ i, a i = 1) (hsb : ∑ i, b i = 1)
    (z : I → E) (B : ℝ) (hdiam : ∀ i j, ‖z i-z j‖^2 ≤ B) :
    (∑ i, ∑ j, finiteResidualCoupling a b i j * ‖z i-z j‖^2) ≤
      B * finiteResidualMass a b := by
  have hs := finiteResidualMass_eq_right a b hsa hsb
  have he (i j : I) : finiteResidualCoupling a b i j * ‖z i-z j‖^2 =
      ((a i-min (a i) (b i))*(b j-min (a j) (b j))/finiteResidualMass a b)*‖z i-z j‖^2 := by
    unfold finiteResidualCoupling
    by_cases hij : i=j
    · subst j; simp
    · simp only [if_neg hij, zero_add]
  simp only [he]
  have hbound : (∑ i, ∑ j,
      ((a i-min (a i) (b i))*(b j-min (a j) (b j))/finiteResidualMass a b)*‖z i-z j‖^2) ≤
      ∑ i, ∑ j, ((a i-min (a i) (b i))*(b j-min (a j) (b j))/finiteResidualMass a b)*B := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hdiam i j)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
        (sub_nonneg.mpr (min_le_right _ _))) (finiteResidualMass_nonneg a b))
  apply hbound.trans
  simp only [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← hs]
  change finiteResidualMass a b * finiteResidualMass a b / finiteResidualMass a b * B ≤ _
  by_cases hr : finiteResidualMass a b = 0
  · simp [hr]
  · rw [mul_div_cancel_right₀ _ hr, mul_comm]

theorem finiteAtomic_wassersteinTwoSq_le_l1 {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : ∑ i, a i = 1) (hsb : ∑ i, b i = 1)
    (z : I → E) (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ i j, ‖z i-z j‖^2 ≤ B) :
    wassersteinTwoSq (finiteAtomicLaw a z ha hsa) (finiteAtomicLaw b z hb hsb) ≤
      B * ∑ i, |a i-b i| := by
  let q := finiteAtomicCoupling a b z z ha hb hsa hsb (finiteResidualCoupling a b)
    (finiteResidualCoupling_nonneg a b ha hb)
    (finiteResidualCoupling_row a b hsa hsb) (finiteResidualCoupling_col a b hsa hsb)
  calc
    _ ≤ quadraticCouplingCost _ _ q := wassersteinTwoSq_le_cost _ _ q
    _ = ∑ i, ∑ j, finiteResidualCoupling a b i j*‖z i-z j‖^2 :=
      finiteAtomicCoupling_cost a b z z ha hb hsa hsb _ _ _ _
    _ ≤ B*finiteResidualMass a b := finiteResidualCoupling_cost_le a b hsa hsb z B hdiam
    _ ≤ _ := mul_le_mul_of_nonneg_left (finiteResidualMass_le_l1 a b) hB

end AmpLean
