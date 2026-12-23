import AmpLean.GaussianModel

/-! Two-sided exponential tails from the exact finite-product Gaussian MGF.
The variance upper bound may exceed the actual variance, including when
the latter is zero. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

theorem standardGaussianVector_linear_subgaussian {D : Type*} [Fintype D]
    (a : D → ℝ) (c : ℝ≥0) (hc : ∑ i, (a i)^2 ≤ c) :
    HasSubgaussianMGF (fun g => ∑ i, a i * g i) c (standardGaussianVector D) := by
  constructor
  · intro t
    by_contra hn
    have hz := mgf_undef hn
    rw [standardGaussianVector_linear_mgf] at hz
    exact Real.exp_ne_zero _ hz
  · intro t
    rw [standardGaussianVector_linear_mgf]
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) (by norm_num)

theorem standardGaussianVector_linear_abs_tail {D : Type*} [Fintype D]
    (a : D → ℝ) (c : ℝ≥0) (hc : ∑ i, (a i)^2 ≤ c)
    (t : ℝ) (ht : 0 ≤ t) :
    (standardGaussianVector D).real {g | t < |∑ i, a i * g i|} ≤
      2 * Real.exp (-t^2 / (2 * c)) := by
  have hp := (standardGaussianVector_linear_subgaussian a c hc).measure_ge_le ht
  have hn := (standardGaussianVector_linear_subgaussian (fun i => -a i) c
    (by simpa only [neg_sq] using hc)).measure_ge_le ht
  have hsub : {g : D → ℝ | t < |∑ i, a i * g i|} ⊆
      {g | t ≤ ∑ i, a i * g i} ∪ {g | t ≤ ∑ i, -a i * g i} := by
    intro g hg
    change t < |∑ i, a i * g i| at hg
    rcases lt_abs.mp hg with h | h
    · exact Or.inl h.le
    · right
      simpa only [neg_mul, Finset.sum_neg_distrib] using h.le
  calc
    _ ≤ (standardGaussianVector D).real
        ({g | t ≤ ∑ i, a i * g i} ∪ {g | t ≤ ∑ i, -a i * g i}) :=
      measureReal_mono hsub
    _ ≤ (standardGaussianVector D).real {g | t ≤ ∑ i, a i * g i} +
        (standardGaussianVector D).real {g | t ≤ ∑ i, -a i * g i} :=
      measureReal_union_le _ _
    _ ≤ _ := by linarith

end AmpLean
