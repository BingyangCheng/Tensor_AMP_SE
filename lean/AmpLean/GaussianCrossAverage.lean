import AmpLean.GaussianRowHistory

/-! Cross terms between an arbitrary history and independent Gaussian
coordinates. Localization needs only convergence of the history row energy. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean

theorem gaussian_cross_average_integral {D : Type*} [Fintype D] (m : D → ℝ) :
    (∫ g, finiteRowAverage (fun i => m i * g i) ∂standardGaussianVector D) = 0 := by
  simp only [finiteRowAverage, integral_const_mul, standardGaussianVector_linear_mean, mul_zero]

theorem gaussian_cross_average_variance {D : Type*} [Fintype D] [Nonempty D]
    (m : D → ℝ) :
    variance (fun g : D → ℝ => finiteRowAverage (fun i => m i * g i))
      (standardGaussianVector D) = finiteRowAverage (fun i => (m i)^2) /
        (Fintype.card D : ℝ) := by
  classical
  have hm : MemLp (fun g : D → ℝ => ∑ i, m i * g i) 2 (standardGaussianVector D) :=
    memLp_finset_sum _ (fun i _ => (standardGaussian_memLp
      (standardGaussianVector_marginal i)).const_mul _)
  have hv : variance (fun g : D → ℝ => ∑ i, m i * g i)
      (standardGaussianVector D) = ∑ i, (m i)^2 := by
    rw [variance_def' hm]
    simpa only [Pi.pow_apply, pow_two, standardGaussianVector_linear_mean, mul_zero, sub_zero]
      using standardGaussianVector_linear_cross_moment m m
  change variance (fun g : D → ℝ => (Fintype.card D : ℝ)⁻¹ * ∑ i, m i * g i) _ = _
  rw [variance_mul, hv]
  unfold finiteRowAverage
  ring

theorem gaussian_cross_average_tail {D : Type*} [Fintype D] [Nonempty D]
    (m : D → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (standardGaussianVector D).real {g | ε ≤ |finiteRowAverage (fun i => m i * g i)|} ≤
      finiteRowAverage (fun i => (m i)^2) / ((Fintype.card D : ℝ) * ε^2) := by
  have hm : MemLp (fun g : D → ℝ => finiteRowAverage (fun i => m i * g i)) 2
      (standardGaussianVector D) :=
    (memLp_finset_sum _ (fun i _ => (standardGaussian_memLp
      (standardGaussianVector_marginal i)).const_mul _)).const_mul _
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hm hε)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    gaussian_cross_average_integral, gaussian_cross_average_variance, div_div] at hr
  simpa only [sub_zero] using hr

theorem gaussian_history_cross_average_tail {Θ D : Type*}
    [MeasurableSpace Θ] [Fintype D] [Nonempty D]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (m : Θ → D → ℝ)
    (hm : ∀ i, Measurable (fun θ => m θ i)) (E : Set Θ) (hE : MeasurableSet E)
    (C : ℝ) (hC : 0 ≤ C) (henergy : ∀ θ ∈ E, finiteRowAverage (fun i => (m θ i)^2) ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    (ν.prod (standardGaussianVector D)).real {z |
      ε ≤ |finiteRowAverage (fun i => m z.1 i * z.2 i)|} ≤
        C / ((Fintype.card D : ℝ) * ε^2) + ν.real Eᶜ := by
  apply history_product_event_bound_real ν (standardGaussianVector D) E hE _
    (measurableSet_le measurable_const
      (((Finset.measurable_sum _ (fun i _ => ((hm i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd))).const_mul _).abs)) _ (by positivity)
  intro θ hθ
  exact (gaussian_cross_average_tail (m θ) ε hε).trans
    (div_le_div_of_nonneg_right (henergy θ hθ) (by positivity))

theorem gaussian_history_cross_average_probability_limit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (m : (n : ℕ) → Θ n → D n → ℝ) (hm : ∀ n i, Measurable (fun θ => m n θ i))
    (L : ℝ) (henergy : ProbabilityLimit ν
      (fun n θ => finiteRowAverage (fun i => (m n θ i)^2)) L)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => m n z.1 i * z.2 i)) 0 := by
  let E := fun n => {θ | dist (finiteRowAverage (fun i => (m n θ i)^2)) L < 1}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt (((Finset.measurable_sum _ (fun i _ => (hm n i).pow_const 2)).const_mul _).dist
      measurable_const) measurable_const
  have hb : Tendsto (fun n => (ν n).real (E n)ᶜ) atTop (𝓝 0) := by
    simpa only [E, Set.compl_setOf, not_lt] using henergy 1 (by norm_num)
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  apply localized_dimension_tail_tendsto _ (fun n => (ν n).real (E n)ᶜ) _
    (|L|+1) (ε^2) (sq_pos_of_pos hε) (fun _ => measureReal_nonneg) _ hdim hb
  intro n
  apply gaussian_history_cross_average_tail (ν n) (m n) (hm n) (E n) (hE n)
    (|L|+1) (by positivity) _ ε hε
  intro θ hθ
  have hlt : |finiteRowAverage (fun i => (m n θ i)^2) - L| < 1 := by
    simpa only [E, Set.mem_setOf_eq, Real.dist_eq] using hθ
  have := (abs_lt.mp hlt).2
  have := le_abs_self L
  linarith

end AmpLean
