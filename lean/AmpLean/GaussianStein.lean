import AmpLean.GaussianModel

/-!
One-dimensional Gaussian Stein identity with its analytic prerequisites.
The bounded-derivative corollary checks these prerequisites from smoothness
and a uniform derivative bound. Multivariate Gaussian regression, external
covariates, and the adaptive source row-law induction are not asserted here.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

theorem standardGaussian_integrable_density {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall (fun _ => gaussianPDF_lt_top)) (g := f))

theorem standardGaussian_density_derivative (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have he : gaussianPDFReal 0 1 = fun y : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y^2/2) := by
    ext y
    simp [gaussianPDFReal]
  rw [he]
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  simp only [id_eq]
  ring

/-- Scalar Gaussian integration by parts. The three integrability assumptions
are explicit analytic prerequisites, not a Stein-identity assumption. -/
theorem standardGaussian_stein {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1))
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have h1 := standardGaussian_integrable_density.mp hf
  have h2 := standardGaussian_integrable_density.mp hf'
  have h3 := standardGaussian_integrable_density.mp hxf
  have hs := integral_mul_deriv_eq_deriv_mul_of_integrable
    standardGaussian_density_derivative hd h2
    (show Integrable (fun x => (-x * gaussianPDFReal 0 1 x) * f x) from by
      convert h3.neg using 1
      ext x
      simp only [Pi.neg_apply]
      ring) h1
  simp only [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    smul_eq_mul]
  have he : (fun x => (-x * gaussianPDFReal 0 1 x) * f x) =
      fun x => -(gaussianPDFReal 0 1 x * (x * f x)) := by
    ext x
    ring
  rw [he, integral_neg, neg_neg] at hs
  exact hs.symm

/-- A globally Lipschitz scalar map has a finite Gaussian second moment,
without requiring it to vanish at zero. -/
theorem standardGaussian_lipschitz_memLp {f : ℝ → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) : MemLp f 2 (gaussianReal 0 1) := by
  have hX : MemLp id 2 (gaussianReal 0 1) := standardGaussian_memLp Measure.map_id
  have hs : LipschitzWith C (fun x => f x - f 0) := by
    intro x y
    simpa only [edist_sub_right] using hf x y
  have hshift := hs.comp_memLp (by simp) hX
  have hsum := hshift.add (memLp_const (f 0))
  convert hsum using 1
  ext x
  simp [Function.comp_def]

/-- Smooth scalar row maps with a bounded derivative satisfy the Stein
identity with all integrability conditions discharged. -/
theorem standardGaussian_stein_bounded_derivative {f f' : ℝ → ℝ} {C : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hbound : ∀ x, ‖f' x‖₊ ≤ C) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hlip : LipschitzWith C f := lipschitzWith_of_nnnorm_deriv_le
    (fun x => (hd x).differentiableAt) (fun x => by rw [(hd x).deriv]; exact hbound x)
  have hF := standardGaussian_lipschitz_memLp hlip
  have hX : MemLp id 2 (gaussianReal 0 1) := standardGaussian_memLp Measure.map_id
  have hi' : Integrable f' (gaussianReal 0 1) :=
    (integrable_const (C : ℝ)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by exact_mod_cast hbound x))
  exact standardGaussian_stein hd (hF.integrable (by norm_num)) hi' (hX.integrable_mul hF)

end AmpLean
