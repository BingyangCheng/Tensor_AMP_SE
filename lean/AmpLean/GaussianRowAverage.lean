import AmpLean.GaussianModel

/-! Row averages of bounded, possibly different functions of independent
Gaussian coordinates. No identical-distribution assumption is imposed on the
row tests. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section RowAverage
variable {D : Type*} [Fintype D]

noncomputable def finiteRowAverage (x : D → ℝ) : ℝ :=
  (Fintype.card D : ℝ)⁻¹ * ∑ i, x i

noncomputable def gaussianRowMean (ψ : D → ℝ → ℝ) : ℝ :=
  finiteRowAverage (fun i => ∫ z, ψ i z ∂gaussianReal 0 1)

theorem gaussian_row_test_memLp (ψ : D → ℝ → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) (i : D) :
    MemLp (fun g : D → ℝ => ψ i (g i)) 2 (standardGaussianVector D) := by
  exact MemLp.of_bound ((hψ i).comp (measurable_pi_apply i)).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun g => by simpa only [Real.norm_eq_abs] using hC i (g i)))

theorem gaussian_row_average_integral (ψ : D → ℝ → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) :
    (∫ g, finiteRowAverage (fun i => ψ i (g i)) ∂standardGaussianVector D) =
      gaussianRowMean ψ := by
  unfold finiteRowAverage gaussianRowMean
  rw [integral_const_mul, integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← standardGaussianVector_marginal i]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (hψ i).aestronglyMeasurable).symm
  · intro i hi
    exact (gaussian_row_test_memLp ψ hψ C hC i).integrable (by norm_num)

theorem gaussian_row_average_variance [Nonempty D]
    (ψ : D → ℝ → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) :
    variance (fun g : D → ℝ => finiteRowAverage (fun i => ψ i (g i)))
      (standardGaussianVector D) ≤ C^2 / (Fintype.card D : ℝ) := by
  have hv (i : D) : variance (fun g : D → ℝ => ψ i (g i))
      (standardGaussianVector D) ≤ C^2 := by
    have h := variance_le_sq_of_bounded (μ := standardGaussianVector D)
      (Filter.Eventually.of_forall (fun g : D → ℝ => abs_le.mp (hC i (g i))))
      ((hψ i).comp (measurable_pi_apply i)).aemeasurable
    convert h using 1 <;> ring
  have hind : Set.Pairwise (↑(Finset.univ : Finset D)) (fun i j =>
      IndepFun (fun g : D → ℝ => ψ i (g i)) (fun g => ψ j (g j))
        (standardGaussianVector D)) := by
    intro i hi j hj hij
    exact (standardGaussianVector_independent.indepFun hij).comp (hψ i) (hψ j)
  have hsum := IndepFun.variance_sum
    (fun i (_ : i ∈ (Finset.univ : Finset D)) => gaussian_row_test_memLp ψ hψ C hC i) hind
  have he : (∑ i, fun g : D → ℝ => ψ i (g i)) = (fun g => ∑ i, ψ i (g i)) := by
    funext g
    simp only [Finset.sum_apply]
  rw [he] at hsum
  change variance (fun g : D → ℝ => (Fintype.card D : ℝ)⁻¹ * ∑ i, ψ i (g i)) _ ≤ _
  rw [variance_mul, hsum]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹ ^ 2 * ∑ _i : D, C^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hv i)) (sq_nonneg _)
    _ = C^2 / (Fintype.card D : ℝ) := by
      have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp <;> ring

theorem gaussian_row_average_tail [Nonempty D]
    (ψ : D → ℝ → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    (standardGaussianVector D).real {g |
      ε ≤ |finiteRowAverage (fun i => ψ i (g i)) - gaussianRowMean ψ|} ≤
        C^2 / ((Fintype.card D : ℝ) * ε^2) := by
  have hm : MemLp (fun g : D → ℝ => finiteRowAverage (fun i => ψ i (g i))) 2
      (standardGaussianVector D) := by
    exact (memLp_finset_sum _ (fun i _ => gaussian_row_test_memLp ψ hψ C hC i)).const_mul _
  have ht := meas_ge_le_variance_div_sq hm hε
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hr
  rw [gaussian_row_average_integral ψ hψ C hC] at hr
  exact hr.trans (by
    simpa only [div_div] using div_le_div_of_nonneg_right
      (gaussian_row_average_variance ψ hψ C hC) (sq_nonneg ε))

end RowAverage
end AmpLean
