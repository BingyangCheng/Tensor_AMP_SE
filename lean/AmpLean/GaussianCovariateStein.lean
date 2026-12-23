import AmpLean.GaussianMultivariateStein

/-! Stein identities with independent external covariates. The product law
allows arbitrary dependence among the components of the external covariate.
These are population identities, not empirical row-law convergence results. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

section Covariates
variable {E D R : Type*} [MeasurableSpace E] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
variable (η : Measure E) [IsProbabilityMeasure η]

/-- Gaussian integration by parts after integrating over an independent
external covariate. The query may have a nonzero covariate-dependent mean. -/
theorem gaussian_covariate_stein (L : Matrix R D ℝ)
    (φ : E → (R → ℝ) → ℝ) (dφ : E → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ e w, HasFDerivAt (φ e) (dφ e w) w)
    (hf : MemLp (fun z : E × (D → ℝ) => φ z.1 (L.mulVec z.2)) 2
      (η.prod (standardGaussianVector D)))
    (hdf : ∀ s, Integrable
      (fun z : E × (D → ℝ) => dφ z.1 (L.mulVec z.2) (Pi.single s 1))
      (η.prod (standardGaussianVector D))) (r : R) :
    ∫ z : E × (D → ℝ), L.mulVec z.2 r * φ z.1 (L.mulVec z.2)
        ∂η.prod (standardGaussianVector D) =
      ∑ s, (L * L.transpose) r s *
        ∫ z : E × (D → ℝ), dφ z.1 (L.mulVec z.2) (Pi.single s 1)
          ∂η.prod (standardGaussianVector D) := by
  have hpsnd : MeasurePreserving (Prod.snd : E × (D → ℝ) → D → ℝ)
      (η.prod (standardGaussianVector D)) (standardGaussianVector D) :=
    ⟨measurable_snd, by simp⟩
  have hprod := ((standardGaussianVector_matrix_memLp L r).comp_measurePreserving hpsnd).integrable_mul hf
  have hda : ∀ᵐ e ∂η, ∀ s, Integrable
      (fun g => dφ e (L.mulVec g) (Pi.single s 1)) (standardGaussianVector D) :=
    ae_all_iff.mpr fun s => (hdf s).prod_right_ae
  calc
    _ = ∫ e, ∫ g, L.mulVec g r * φ e (L.mulVec g) ∂standardGaussianVector D ∂η :=
      integral_prod _ hprod
    _ = ∫ e, ∑ s, (L * L.transpose) r s *
        ∫ g, dφ e (L.mulVec g) (Pi.single s 1) ∂standardGaussianVector D ∂η := by
      apply integral_congr_ae
      filter_upwards [hf.aestronglyMeasurable.prodMk_left,
        hf.integrable_sq.prod_right_ae, hda] with e hme hsq he
      exact gaussian_linear_stein L (φ e) (dφ e) (hd e)
        ((memLp_two_iff_integrable_sq hme).mpr hsq) he r
    _ = _ := by
      rw [integral_finset_sum _ (fun s _ => (hdf s).integral_prod_left.const_mul _)]
      apply Finset.sum_congr rfl
      intro s _
      rw [integral_const_mul, ← integral_prod _ (hdf s)]

omit [DecidableEq R] in
/-- A uniform Lipschitz bound in the field and a square-integrable value at
zero imply a square-integrable query under the independent covariate/Gaussian law. -/
theorem gaussian_covariate_lipschitz_memLp (L : Matrix R D ℝ)
    (φ : E → (R → ℝ) → ℝ) {C : ℝ≥0}
    (hm : Measurable (fun z : E × (R → ℝ) => φ z.1 z.2))
    (hlip : ∀ e, LipschitzWith C (φ e)) (hzero : MemLp (fun e => φ e 0) 2 η) :
    MemLp (fun z : E × (D → ℝ) => φ z.1 (L.mulVec z.2)) 2
      (η.prod (standardGaussianVector D)) := by
  have hpfst : MeasurePreserving (Prod.fst : E × (D → ℝ) → E)
      (η.prod (standardGaussianVector D)) η := ⟨measurable_fst, by simp⟩
  have hpsnd : MeasurePreserving (Prod.snd : E × (D → ℝ) → D → ℝ)
      (η.prod (standardGaussianVector D)) (standardGaussianVector D) :=
    ⟨measurable_snd, by simp⟩
  have hX := (Matrix.toLin' L).toContinuousLinearMap.comp_memLp' standardGaussianVector_memLp
  have hb := (hzero.norm.comp_measurePreserving hpfst).add
    ((hX.norm.comp_measurePreserving hpsnd).const_mul (C : ℝ))
  apply hb.mono'
    (hm.comp (measurable_fst.prodMk
      ((Matrix.toLin' L).toContinuousLinearMap.continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  filter_upwards [] with z
  have h := (hlip z.1).norm_sub_le (L.mulVec z.2) 0
  simp only [sub_zero] at h
  change ‖φ z.1 (L.mulVec z.2)‖ ≤ ‖φ z.1 0‖ + C * ‖L.mulVec z.2‖
  calc
    _ = ‖(φ z.1 (L.mulVec z.2) - φ z.1 0) + φ z.1 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖φ z.1 (L.mulVec z.2) - φ z.1 0‖ + ‖φ z.1 0‖ := norm_add_le _ _
    _ ≤ C * ‖L.mulVec z.2‖ + ‖φ z.1 0‖ := add_le_add_right h _
    _ = _ := add_comm _ _

/-- The source row-map regularity discharges the product-law integrability
conditions: a bounded history derivative and an L2 value at zero suffice. -/
theorem gaussian_covariate_stein_bounded_derivative (L : Matrix R D ℝ)
    (φ : E → (R → ℝ) → ℝ) (dφ : E → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hm : Measurable (fun z : E × (R → ℝ) => φ z.1 z.2))
    (hdm : Measurable (fun z : E × (R → ℝ) => dφ z.1 z.2))
    (hd : ∀ e w, HasFDerivAt (φ e) (dφ e w) w)
    (hb : ∀ e w, ‖dφ e w‖₊ ≤ C) (hzero : MemLp (fun e => φ e 0) 2 η) (r : R) :
    ∫ z : E × (D → ℝ), L.mulVec z.2 r * φ z.1 (L.mulVec z.2)
        ∂η.prod (standardGaussianVector D) =
      ∑ s, (L * L.transpose) r s *
        ∫ z : E × (D → ℝ), dφ z.1 (L.mulVec z.2) (Pi.single s 1)
          ∂η.prod (standardGaussianVector D) := by
  have hlip (e : E) : LipschitzWith C (φ e) := lipschitzWith_of_nnnorm_fderiv_le
    (fun w => (hd e w).differentiableAt) (fun w => by rw [(hd e w).fderiv]; exact hb e w)
  apply gaussian_covariate_stein η L φ dφ hd
    (gaussian_covariate_lipschitz_memLp η L φ hm hlip hzero)
  intro s
  have hdm' := hdm.comp (measurable_fst.prodMk
    ((Matrix.toLin' L).toContinuousLinearMap.continuous.measurable.comp measurable_snd))
  apply (integrable_const (C : ℝ)).mono'
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single s (1 : ℝ) : R → ℝ)).continuous.measurable.comp hdm').aestronglyMeasurable
  filter_upwards [] with z
  calc
    ‖dφ z.1 (L.mulVec z.2) (Pi.single s 1)‖ ≤
        ‖dφ z.1 (L.mulVec z.2)‖ * ‖(Pi.single s 1 : R → ℝ)‖ :=
      (dφ z.1 (L.mulVec z.2)).le_opNorm _
    _ ≤ C := by
      simp only [Pi.norm_single, norm_one, mul_one]
      exact_mod_cast hb z.1 (L.mulVec z.2)

/-- Multiplication by the inverse history covariance identifies the expected
history derivative. This is the population equality used in the source Stein step. -/
theorem gaussian_covariate_stein_regression (L : Matrix R D ℝ)
    (φ : E → (R → ℝ) → ℝ) (dφ : E → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ e w, HasFDerivAt (φ e) (dφ e w) w)
    (hf : MemLp (fun z : E × (D → ℝ) => φ z.1 (L.mulVec z.2)) 2
      (η.prod (standardGaussianVector D)))
    (hdf : ∀ s, Integrable
      (fun z : E × (D → ℝ) => dφ z.1 (L.mulVec z.2) (Pi.single s 1))
      (η.prod (standardGaussianVector D)))
    (hcov : IsUnit (L * L.transpose)) :
    (L * L.transpose)⁻¹.mulVec
      (fun r => ∫ z : E × (D → ℝ), L.mulVec z.2 r * φ z.1 (L.mulVec z.2)
        ∂η.prod (standardGaussianVector D)) =
      fun r => ∫ z : E × (D → ℝ), dφ z.1 (L.mulVec z.2) (Pi.single r 1)
        ∂η.prod (standardGaussianVector D) := by
  have he := funext (gaussian_covariate_stein η L φ dφ hd hf hdf)
  rw [he]
  change (L * L.transpose)⁻¹.mulVec ((L * L.transpose).mulVec _) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hcov), Matrix.one_mulVec]

end Covariates

end AmpLean
