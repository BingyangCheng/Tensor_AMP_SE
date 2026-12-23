import AmpLean.GaussianRowHistory

/-! Finite independent row blocks, with a fixed probability law that may be
multivariate. The row tests can vary with the index and an arbitrary history.
Concentration uses only boundedness of the tests, not moments of the history. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 1400000

section Product
variable {D U Z : Type*} [Fintype D] [Fintype U] [MeasurableSpace Z]
    (χ : Measure Z) [IsProbabilityMeasure χ]

theorem independentRows_marginal (i : D) :
    (Measure.pi (fun _ : D => χ)).map (fun g => g i) = χ := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have he : (fun g : D → Z => g i) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ => Set.univ) i s) := by
    ext g
    simp [Set.mem_pi, Function.update_apply, apply_ite]
  rw [he, Measure.pi_pi]
  simp [Function.update_apply, apply_ite]

theorem independentRows_independent :
    iIndepFun (fun i (g : D → Z) => g i) (Measure.pi (fun _ : D => χ)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  simp only [independentRows_marginal]
  exact Measure.map_id

theorem independentRows_projection (e : U → D) (he : Function.Injective e) :
    MeasurePreserving (fun g : D → Z => fun i : U => g (e i))
      (Measure.pi (fun _ : D => χ)) (Measure.pi (fun _ : U => χ)) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (e i)), ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : U => (measurable_pi_apply (e i)).aemeasurable)).mp
      ((independentRows_independent (D := D) χ).precomp he)
  simpa only [independentRows_marginal] using h

end Product

section Average
variable {D Z : Type*} [Fintype D] [MeasurableSpace Z]
    (χ : Measure Z) [IsProbabilityMeasure χ]

noncomputable def independentRowMean (ψ : D → Z → ℝ) : ℝ :=
  finiteRowAverage (fun i => ∫ z, ψ i z ∂χ)

theorem independent_row_test_memLp (ψ : D → Z → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) (i : D) :
    MemLp (fun g : D → Z => ψ i (g i)) 2 (Measure.pi (fun _ : D => χ)) := by
  exact MemLp.of_bound ((hψ i).comp (measurable_pi_apply i)).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun g => by simpa only [Real.norm_eq_abs] using hC i (g i)))

theorem independent_row_average_integral (ψ : D → Z → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) :
    (∫ g, finiteRowAverage (fun i => ψ i (g i)) ∂Measure.pi (fun _ : D => χ)) =
      independentRowMean χ ψ := by
  unfold finiteRowAverage independentRowMean
  rw [integral_const_mul, integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := integral_map (μ := Measure.pi (fun _ : D => χ))
      (measurable_pi_apply i).aemeasurable (hψ i).aestronglyMeasurable
    rw [independentRows_marginal] at h
    exact h.symm
  · intro i hi
    exact (independent_row_test_memLp χ ψ hψ C hC i).integrable (by norm_num)

theorem independent_row_average_variance [Nonempty D]
    (ψ : D → Z → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) :
    variance (fun g : D → Z => finiteRowAverage (fun i => ψ i (g i)))
      (Measure.pi (fun _ : D => χ)) ≤ C^2 / (Fintype.card D : ℝ) := by
  have hv (i : D) : variance (fun g : D → Z => ψ i (g i))
      (Measure.pi (fun _ : D => χ)) ≤ C^2 := by
    have h := variance_le_sq_of_bounded (μ := Measure.pi (fun _ : D => χ))
      (Filter.Eventually.of_forall (fun g : D → Z => abs_le.mp (hC i (g i))))
      ((hψ i).comp (measurable_pi_apply i)).aemeasurable
    convert h using 1; ring
  have hind : Set.Pairwise (↑(Finset.univ : Finset D)) (fun i j =>
      IndepFun (fun g : D → Z => ψ i (g i)) (fun g => ψ j (g j))
        (Measure.pi (fun _ : D => χ))) := by
    intro i hi j hj hij
    exact ((independentRows_independent χ).indepFun hij).comp (hψ i) (hψ j)
  have hsum := IndepFun.variance_sum
    (fun i (_ : i ∈ (Finset.univ : Finset D)) => independent_row_test_memLp χ ψ hψ C hC i) hind
  have he : (∑ i, fun g : D → Z => ψ i (g i)) = (fun g => ∑ i, ψ i (g i)) := by
    funext g
    simp only [Finset.sum_apply]
  rw [he] at hsum
  change variance (fun g : D → Z => (Fintype.card D : ℝ)⁻¹ * ∑ i, ψ i (g i)) _ ≤ _
  rw [variance_mul, hsum]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹ ^ 2 * ∑ _i : D, C^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hv i)) (sq_nonneg _)
    _ = C^2 / (Fintype.card D : ℝ) := by
      have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp; ring

theorem independent_row_average_tail [Nonempty D]
    (ψ : D → Z → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (C : ℝ) (hC : ∀ i z, |ψ i z| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : D => χ)).real {g |
      ε ≤ |finiteRowAverage (fun i => ψ i (g i)) - independentRowMean χ ψ|} ≤
        C^2 / ((Fintype.card D : ℝ) * ε^2) := by
  have hm : MemLp (fun g : D → Z => finiteRowAverage (fun i => ψ i (g i))) 2
      (Measure.pi (fun _ : D => χ)) :=
    (memLp_finset_sum _ (fun i _ => independent_row_test_memLp χ ψ hψ C hC i)).const_mul _
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hm hε)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    independent_row_average_integral χ ψ hψ C hC] at hr
  exact hr.trans (by
    simpa only [div_div] using div_le_div_of_nonneg_right
      (independent_row_average_variance χ ψ hψ C hC) (sq_nonneg ε))

end Average

theorem measurable_independentRowMean {Θ D Z : Type*}
    [MeasurableSpace Θ] [Fintype D] [MeasurableSpace Z]
    (χ : Measure Z) [IsProbabilityMeasure χ] (ψ : Θ → D → Z → ℝ)
    (hψ : ∀ i, Measurable (fun z : Θ × Z => ψ z.1 i z.2)) :
    Measurable (fun θ => independentRowMean χ (ψ θ)) := by
  unfold independentRowMean finiteRowAverage
  exact (Finset.measurable_sum _ (fun i _ =>
    ((hψ i).stronglyMeasurable.integral_prod_right').measurable)).const_mul _

theorem independent_history_row_average_tail {Θ D Z : Type*}
    [MeasurableSpace Θ] [Fintype D] [Nonempty D] [MeasurableSpace Z]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (χ : Measure Z) [IsProbabilityMeasure χ]
    (ψ : Θ → D → Z → ℝ) (hψ : ∀ i, Measurable (fun z : Θ × Z => ψ z.1 i z.2))
    (C : ℝ) (hC : ∀ θ i z, |ψ θ i z| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    (ν.prod (Measure.pi (fun _ : D => χ))).real {z |
      ε ≤ |finiteRowAverage (fun i => ψ z.1 i (z.2 i)) - independentRowMean χ (ψ z.1)|} ≤
        C^2 / ((Fintype.card D : ℝ) * ε^2) := by
  have hm : Measurable (fun z : Θ × (D → Z) =>
      finiteRowAverage (fun i => ψ z.1 i (z.2 i))) := by
    exact (Finset.measurable_sum _ (fun i _ => (hψ i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).const_mul _
  have ht := history_product_event_bound_real ν (Measure.pi (fun _ : D => χ))
    Set.univ MeasurableSet.univ _
    (measurableSet_le measurable_const
      ((hm.sub ((measurable_independentRowMean χ ψ hψ).comp measurable_fst)).abs))
    (C^2 / ((Fintype.card D : ℝ) * ε^2)) (by positivity) (by
      intro θ hθ
      simpa only [Set.mem_setOf_eq] using independent_row_average_tail χ (ψ θ)
        (fun i => (hψ i).comp (measurable_const.prodMk measurable_id)) C (hC θ) ε hε)
  simpa only [Set.compl_univ, measureReal_empty, add_zero] using ht

theorem independent_history_row_average_limit {Θ D : ℕ → Type*} {Z : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [MeasurableSpace Z]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (χ : Measure Z) [IsProbabilityMeasure χ]
    (ψ : (n : ℕ) → Θ n → D n → Z → ℝ)
    (hψ : ∀ n i, Measurable (fun z : Θ n × Z => ψ n z.1 i z.2))
    (C : ℝ) (hC : ∀ n θ i z, |ψ n θ i z| ≤ C)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (L : ℝ) (hmean : ProbabilityLimit ν (fun n θ => independentRowMean χ (ψ n θ)) L) :
    ProbabilityLimit (fun n => (ν n).prod (Measure.pi (fun _ : D n => χ)))
      (fun n z => finiteRowAverage (fun i => ψ n z.1 i (z.2 i))) L := by
  have hf : ProbabilityLimit (fun n => (ν n).prod (Measure.pi (fun _ : D n => χ)))
      (fun n z => finiteRowAverage (fun i => ψ n z.1 i (z.2 i)) -
        independentRowMean χ (ψ n z.1)) 0 := by
    intro ε hε
    simp only [Real.dist_eq, sub_zero]
    apply localized_dimension_tail_tendsto _ (fun _ => 0) _ (C^2) (ε^2) (sq_pos_of_pos hε)
      (fun _ => measureReal_nonneg) _ hdim tendsto_const_nhds
    intro n
    simpa only [add_zero] using independent_history_row_average_tail (ν n) χ
      (ψ n) (hψ n) C (hC n) ε hε
  have hm := probabilityLimit_product_fst ν (fun n => Measure.pi (fun _ : D n => χ)) _ L hmean
  have h := probabilityLimit_continuousAt _ _ (0,L)
    (probabilityLimit_prod _ _ _ 0 L hf hm) (fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  simpa only [sub_add_cancel, zero_add] using h

end AmpLean
