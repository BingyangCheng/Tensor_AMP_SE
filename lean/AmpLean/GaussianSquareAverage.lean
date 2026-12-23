import AmpLean.GaussianStein
import AmpLean.GaussianRowHistory

/-! Gaussian square averages. Polynomial integrability and the fourth moment
are derived from the Gaussian law, rather than assumed for the row history. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean

theorem standardGaussian_integrable_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : μ.map X = gaussianReal 0 1) (k : ℕ) :
    Integrable (fun ω => (X ω)^k) μ := by
  have ht : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [standardGaussian_exp_domain hX, interior_univ]
    trivial
  exact integrable_pow_of_mem_interior_integrableExpSet ht k

theorem standardGaussian_fourth_moment :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  have h := standardGaussian_stein
    (f := fun x : ℝ => x^3) (f' := fun x => 3*x^2)
    (fun x => by simpa using (hasDerivAt_id x).pow 3)
    (standardGaussian_integrable_pow Measure.map_id 3)
    ((standardGaussian_integrable_pow Measure.map_id 2).const_mul 3)
    (by convert standardGaussian_integrable_pow Measure.map_id 4 using 1
        ext x
        simp only [id_eq]
        ring)
  have he : (fun x : ℝ => x*x^3) = (fun x => x^4) := by ext x; ring
  rw [he, integral_const_mul] at h
  have h2 : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 :=
    standardGaussian_second_moment Measure.map_id
  rw [h2] at h
  simpa using h

theorem standardGaussian_square_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : μ.map X = gaussianReal 0 1) :
    MemLp (fun ω => (X ω)^2) 2 μ := by
  apply (memLp_two_iff_integrable_sq ((standardGaussian_memLp hX).aestronglyMeasurable.pow 2)).2
  simpa only [Pi.pow_apply, ← pow_mul] using standardGaussian_integrable_pow hX 4

theorem gaussian_square_average_integral {D : Type*} [Fintype D] [Nonempty D] :
    (∫ g : D → ℝ, finiteRowAverage (fun i => (g i)^2) ∂standardGaussianVector D) = 1 := by
  unfold finiteRowAverage
  rw [integral_const_mul, integral_finset_sum]
  · simp [standardGaussian_second_moment (standardGaussianVector_marginal _),
      Fintype.card_ne_zero]
  · intro i hi
    exact standardGaussian_integrable_pow (standardGaussianVector_marginal i) 2

theorem gaussian_square_average_variance {D : Type*} [Fintype D] [Nonempty D] :
    variance (fun g : D → ℝ => finiteRowAverage (fun i => (g i)^2))
      (standardGaussianVector D) = 2 / (Fintype.card D : ℝ) := by
  have hv (i : D) : variance (fun g : D → ℝ => (g i)^2) (standardGaussianVector D) = 2 := by
    rw [variance_def' (standardGaussian_square_memLp (standardGaussianVector_marginal i))]
    have h4 : (∫ g : D → ℝ, (g i)^4 ∂standardGaussianVector D) = 3 := by
      rw [← standardGaussian_fourth_moment, ← standardGaussianVector_marginal i]
      exact (integral_map (μ := standardGaussianVector D)
        (measurable_pi_apply i).aemeasurable
        (show Measurable (fun x : ℝ => x^4) from measurable_id.pow_const 4).aestronglyMeasurable).symm
    simpa only [Pi.pow_apply, ← pow_mul, standardGaussian_second_moment
      (standardGaussianVector_marginal i), h4] using (show (3:ℝ) - 1^2 = 2 by norm_num)
  have hind : Set.Pairwise (↑(Finset.univ : Finset D)) (fun i j =>
      IndepFun (fun g : D → ℝ => (g i)^2) (fun g => (g j)^2) (standardGaussianVector D)) := by
    intro i hi j hj hij
    exact (standardGaussianVector_independent.indepFun hij).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hs := IndepFun.variance_sum
    (fun i (_ : i ∈ (Finset.univ : Finset D)) =>
      standardGaussian_square_memLp (standardGaussianVector_marginal i)) hind
  have he : (∑ i, fun g : D → ℝ => (g i)^2) = (fun g => ∑ i, (g i)^2) := by
    funext g
    simp only [Finset.sum_apply]
  rw [he] at hs
  change variance (fun g : D → ℝ => (Fintype.card D : ℝ)⁻¹ * ∑ i, (g i)^2) _ = _
  rw [variance_mul, hs]
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp <;> ring

theorem gaussian_square_average_tail {D : Type*} [Fintype D] [Nonempty D]
    (ε : ℝ) (hε : 0 < ε) :
    (standardGaussianVector D).real {g | ε ≤ |finiteRowAverage (fun i => (g i)^2) - 1|} ≤
      2 / ((Fintype.card D : ℝ) * ε^2) := by
  have hm : MemLp (fun g : D → ℝ => finiteRowAverage (fun i => (g i)^2)) 2
      (standardGaussianVector D) :=
    (memLp_finset_sum _ (fun i _ => standardGaussian_square_memLp
      (standardGaussianVector_marginal i))).const_mul _
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hm hε)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    gaussian_square_average_integral, gaussian_square_average_variance, div_div] at hr
  exact hr

theorem gaussian_square_average_probability_limit {D : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => standardGaussianVector (D n))
      (fun n g => finiteRowAverage (fun i => (g i)^2)) 1 := by
  intro ε hε
  simp only [Real.dist_eq]
  apply localized_dimension_tail_tendsto _ (fun _ => 0) _ 2 (ε^2) (sq_pos_of_pos hε)
    (fun _ => measureReal_nonneg) _ hdim tendsto_const_nhds
  intro n
  simpa only [add_zero] using gaussian_square_average_tail (D := D n) ε hε

end AmpLean
