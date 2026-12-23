import AmpLean.SourceTensorFieldBound

/-! The Gaussian field bound holds over the entire query ball, including
queries chosen adaptively from the same tensor. `SourcePathLocalization`
controls the finite history, and `SourceFilledPathComparison` compares the
original and regularized paths on a common event. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean

noncomputable def gaussianTensorThreshold (p : ℕ) (a : ℝ) : ℝ :=
  2 * a * Real.sqrt (2 * ((p : ℝ) * Real.log (4 * p + 5 : ℕ) + 1))

theorem gaussianTensorThreshold_nonneg (p : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ gaussianTensorThreshold p a := by unfold gaussianTensorThreshold; positivity

theorem gaussian_tensor_norm_failure_limit {D : ℕ → Type*} [∀ n, Fintype (D n)] {p : ℕ}
    (γ : (n : ℕ) → (Fin p → D n) → ℝ) (a : ℝ) (ha : 0 < a)
    (hγ : ∀ n w, |γ n w| ≤ a)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    Tendsto (fun n => (standardGaussianVector (Fin p → D n)).real
      {G | gaussianTensorThreshold p a * Real.sqrt (Fintype.card (D n) : ℝ) <
        ‖orderedTensorForm (fun w => γ n w * G w)‖}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (show (standardGaussianVector (Fin p → D n)).real
      {G | gaussianTensorThreshold p a * Real.sqrt (Fintype.card (D n) : ℝ) <
        ‖orderedTensorForm (fun w => γ n w * G w)‖} ≤ 2 * Real.exp (-(Fintype.card (D n) : ℝ)) from by
      simpa only [gaussianTensorThreshold, neg_mul, one_mul] using
        gaussian_tensor_norm_sqrt_dim_tail (γ n) a ha (hγ n) 1 (by norm_num)))
  simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2

theorem source_field_ball_tail {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 < a)
    (hγ : ∀ w, |γ w| ≤ a) (R : ℝ) :
    (standardGaussianVector (Fin p → D)).real
      {G | ∃ f : D → ℝ,
        ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f‖ ≤ R ∧
        ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) * Real.sqrt (Fintype.card D : ℝ) <
          ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery f γ).mulVec G)‖} ≤
      2 * Real.exp (-(Fintype.card D : ℝ)) := by
  have hsub : {G | ∃ f : D → ℝ,
      ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f‖ ≤ R ∧
      ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) * Real.sqrt (Fintype.card D : ℝ) <
        ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery f γ).mulVec G)‖} ⊆
      {G | gaussianTensorThreshold p a * Real.sqrt (Fintype.card D : ℝ) <
        ‖orderedTensorForm (fun w => γ w * G w)‖} := by
    rintro G ⟨f, hf, hbad⟩
    change gaussianTensorThreshold p a * Real.sqrt (Fintype.card D : ℝ) <
      ‖orderedTensorForm (fun w => γ w * G w)‖
    by_contra hn
    have ht := le_of_not_gt hn
    have hb := finite_source_field_uniform_bound hp f γ G R (gaussianTensorThreshold p a)
      (gaussianTensorThreshold_nonneg p a ha.le) hf ht
    exact (not_lt_of_ge hb) hbad
  calc
    _ ≤ (standardGaussianVector (Fin p → D)).real
        {G | gaussianTensorThreshold p a * Real.sqrt (Fintype.card D : ℝ) <
          ‖orderedTensorForm (fun w => γ w * G w)‖} := measureReal_mono hsub
    _ ≤ _ := by
      simpa only [gaussianTensorThreshold, neg_mul, one_mul] using
        gaussian_tensor_norm_sqrt_dim_tail γ a ha hγ 1 (by norm_num)

theorem source_field_ball_failure_limit {D : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (hp : 0 < p) (γ : (n : ℕ) → (Fin p → D n) → ℝ) (a : ℝ) (ha : 0 < a)
    (hγ : ∀ n w, |γ n w| ≤ a) (R : ℝ)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    Tendsto (fun n => (standardGaussianVector (Fin p → D n)).real
      {G | ∃ f : D n → ℝ,
        ‖(Real.sqrt (Fintype.card (D n) : ℝ))⁻¹ • (WithLp.equiv 2 (D n → ℝ)).symm f‖ ≤ R ∧
        ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) * Real.sqrt (Fintype.card (D n) : ℝ) <
          ‖(WithLp.equiv 2 (D n → ℝ)).symm ((finiteSingleSourceQuery f (γ n)).mulVec G)‖})
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => source_field_ball_tail hp (γ n) a ha (hγ n) R)
  simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2

/-- Pull the uniform tensor event back to the actual probability space.
No independence between the adaptive query and tensor is assumed. -/
theorem source_adaptive_field_ball_tail {Ω D : Type*} [MeasurableSpace Ω]
    [Fintype D] [DecidableEq D] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hp : 0 < p) (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 < a)
    (hγ : ∀ w, |γ w| ≤ a) (G : Ω → (Fin p → D) → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → D))
    (f : Ω → D → ℝ) (R : ℝ) :
    μ.real {ω |
      ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm (f ω)‖ ≤ R ∧
      ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) * Real.sqrt (Fintype.card D : ℝ) <
        ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery (f ω) γ).mulVec (G ω))‖} ≤
      2 * Real.exp (-(Fintype.card D : ℝ)) := by
  let E : Set ((Fin p → D) → ℝ) :=
    {g | gaussianTensorThreshold p a * Real.sqrt (Fintype.card D : ℝ) <
      ‖orderedTensorForm (fun w => γ w * g w)‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_gaussianTensorNorm γ)
  have hsub : {ω |
      ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm (f ω)‖ ≤ R ∧
      ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) * Real.sqrt (Fintype.card D : ℝ) <
        ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery (f ω) γ).mulVec (G ω))‖} ⊆ G ⁻¹' E := by
    rintro ω ⟨hf, hbad⟩
    change gaussianTensorThreshold p a * Real.sqrt (Fintype.card D : ℝ) <
      ‖orderedTensorForm (fun w => γ w * G ω w)‖
    by_contra hn
    exact (not_lt_of_ge (finite_source_field_uniform_bound hp (f ω) γ (G ω) R
      (gaussianTensorThreshold p a) (gaussianTensorThreshold_nonneg p a ha.le)
      hf (le_of_not_gt hn))) hbad
  have hmap : μ.real (G ⁻¹' E) = (standardGaussianVector (Fin p → D)).real E := by
    rw [← hnoise]
    change (μ (G ⁻¹' E)).toReal = ((μ.map G) E).toReal
    rw [Measure.map_apply hG hE]
  calc
    _ ≤ μ.real (G ⁻¹' E) := measureReal_mono hsub
    _ = _ := hmap
    _ ≤ _ := by
      simpa only [E, gaussianTensorThreshold, neg_mul, one_mul] using
        gaussian_tensor_norm_sqrt_dim_tail γ a ha hγ 1 (by norm_num)

/-- A one-step localization estimate for a possibly unbounded adaptive query:
only the query's own tail and a universal Gaussian failure probability remain. -/
theorem source_adaptive_field_tail {Ω D : Type*} [MeasurableSpace Ω]
    [Fintype D] [DecidableEq D] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hp : 0 < p) (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 < a)
    (hγ : ∀ w, |γ w| ≤ a) (G : Ω → (Fin p → D) → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → D))
    (f : Ω → D → ℝ) (R : ℝ) :
    μ.real {ω | ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) *
      Real.sqrt (Fintype.card D : ℝ) <
        ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery (f ω) γ).mulVec (G ω))‖} ≤
      μ.real {ω | R < ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ •
        (WithLp.equiv 2 (D → ℝ)).symm (f ω)‖} +
      2 * Real.exp (-(Fintype.card D : ℝ)) := by
  let B : Set Ω := {ω | ((p : ℝ) * gaussianTensorThreshold p a * R^(p - 1)) *
    Real.sqrt (Fintype.card D : ℝ) <
      ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery (f ω) γ).mulVec (G ω))‖}
  let A : Set Ω := {ω | R < ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ •
    (WithLp.equiv 2 (D → ℝ)).symm (f ω)‖}
  have hsub : B ⊆ A ∪ (Aᶜ ∩ B) := by intro ω hω; by_cases h : ω ∈ A <;> simp_all
  have hgood : μ.real (Aᶜ ∩ B) ≤ 2 * Real.exp (-(Fintype.card D : ℝ)) := by
    simpa only [A, B, Set.compl_setOf, ← Set.setOf_and, not_lt] using
      source_adaptive_field_ball_tail μ hp γ a ha hγ G hG hnoise f R
  calc
    _ ≤ μ.real (A ∪ (Aᶜ ∩ B)) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real (Aᶜ ∩ B) := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left hgood _

end AmpLean
