import AmpLean.SourceHistoryCovariance
import AmpLean.GaussianRegressionAppend

/-! Identification of the source Gaussian history extension. The old field
kernel is invertible, but the full kernel and the new Schur variance may be
singular. The final product-law identity retains independence from arbitrary
static row covariates. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

section SourceHistory
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
variable {p : ℕ} (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S)

theorem sourceMomentKernel_posSemidef
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef) :
    (sourceMomentKernel γ Q s).PosSemidef := by
  exact hG.submatrix Option.some

theorem sourceMomentVariance_nonneg_of_full_kernel
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    0 ≤ sourceMomentVariance γ Q s := by
  let G := sourceFullMomentKernel γ Q s
  let β := sourceMomentRegression γ Q s
  let w : Option R → ℝ := fun r => r.elim 1 (fun a => -β a)
  have he := sourceMomentRegression_normal_equation γ Q s hK
  have hold (r : R) : G.mulVec w (some r) = 0 := by
    have h := congrFun he r
    change (∑ t, G (some r) (some t) * β t) = G (some r) none at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, w, Option.elim,
      mul_one, mul_neg, Finset.sum_neg_distrib]
    rw [h]
    ring
  have hnew : G.mulVec w none = sourceMomentVariance γ Q s := by
    have hs (r : R) : G none (some r) = G (some r) none := by
      simpa only [star_trivial] using (hG.1.apply (some r) none)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, w, Option.elim,
      mul_one, mul_neg, Finset.sum_neg_distrib, hs]
    change G none none - ∑ r, G (some r) none * β r = _
    rfl
  have h := hG.2 w
  change 0 ≤ dotProduct w (G.mulVec w) at h
  simp only [dotProduct, Fintype.sum_option, hnew, hold,
    mul_zero, Finset.sum_const_zero, add_zero] at h
  simpa [w] using h

theorem sourceGaussianHistoryFactor_covariance
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    let A := gaussianRegressionFactor (sourceMomentKernel_posSemidef γ Q s hG).sqrt
      (sourceMomentRegression γ Q s) (Real.sqrt (sourceMomentVariance γ Q s))
    A * A.transpose = sourceFullMomentKernel γ Q s := by
  dsimp only
  let hOld := sourceMomentKernel_posSemidef γ Q s hG
  have ht : hOld.sqrt.transpose = hOld.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hOld.posSemidef_sqrt.isHermitian
  have hL : hOld.sqrt * hOld.sqrt.transpose = sourceMomentKernel γ Q s := by
    rw [ht, hOld.sqrt_mul_self]
  have hn := sourceMomentRegression_normal_equation γ Q s hK
  have hv := sourceMomentVariance_nonneg_of_full_kernel γ Q s hG hK
  ext r t
  cases r with
  | some r =>
    cases t with
    | some t => rw [gaussianRegressionFactor_covariance_old, hL]; rfl
    | none => rw [gaussianRegressionFactor_covariance_cross, hL, hn]; rfl
  | none =>
    cases t with
    | some t =>
      rw [show (gaussianRegressionFactor hOld.sqrt (sourceMomentRegression γ Q s)
          (Real.sqrt (sourceMomentVariance γ Q s)) *
          (gaussianRegressionFactor hOld.sqrt (sourceMomentRegression γ Q s)
            (Real.sqrt (sourceMomentVariance γ Q s))).transpose) none (some t) =
          (gaussianRegressionFactor hOld.sqrt (sourceMomentRegression γ Q s)
          (Real.sqrt (sourceMomentVariance γ Q s)) *
          (gaussianRegressionFactor hOld.sqrt (sourceMomentRegression γ Q s)
            (Real.sqrt (sourceMomentVariance γ Q s))).transpose) (some t) none by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]]
      rw [gaussianRegressionFactor_covariance_cross, hL, hn]
      simpa only [star_trivial, sourceMomentCross, sourceFullMomentKernel] using
        (hG.1.apply (some t) none).symm
    | none =>
      rw [gaussianRegressionFactor_covariance_new, hL, hn, Real.sq_sqrt hv]
      simp only [sourceMomentVariance, sourceFullMomentKernel, dotProduct_comm]
      ring

/-- A complete distribution identity, not only a covariance calculation. -/
theorem source_gaussian_history_extension
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ((((standardGaussianVector R).map
      (sourceMomentKernel_posSemidef γ Q s hG).sqrt.mulVec).prod
        (gaussianReal 0 1)).map
      (appendGaussianRegression (sourceMomentRegression γ Q s)
        (Real.sqrt (sourceMomentVariance γ Q s)))) =
      (standardGaussianVector (Option R)).map hG.sqrt.mulVec := by
  rw [gaussianRegressionFactor_product_law]
  apply gaussian_linear_image_eq_of_covariance_eq
  have ht : hG.sqrt.transpose = hG.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hG.posSemidef_sqrt.isHermitian
  rw [ht, hG.sqrt_mul_self]
  exact sourceGaussianHistoryFactor_covariance γ Q s hG hK

end SourceHistory

/-- Reassociation followed by a Gaussian history update leaves the static
covariate law as a separate product factor. -/
theorem gaussianRegressionAppend_covariate_product {E R : Type*}
    [MeasurableSpace E] [Fintype R]
    (η : Measure E) [SFinite η] (ρ : Measure (R → ℝ)) [SFinite ρ]
    (β : R → ℝ) (c : ℝ) :
    ((η.prod ρ).prod (gaussianReal 0 1)).map
      (fun z : (E × (R → ℝ)) × ℝ =>
        (z.1.1, appendGaussianRegression β c (z.1.2, z.2))) =
      η.prod ((ρ.prod (gaussianReal 0 1)).map (appendGaussianRegression β c)) := by
  have hp := Measure.map_prod_map η (ρ.prod (gaussianReal 0 1))
    measurable_id (measurable_appendGaussianRegression β c)
  rw [Measure.map_id] at hp
  rw [hp, ← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap (measurable_appendGaussianRegression β c))
      MeasurableEquiv.prodAssoc.measurable]
  rfl

theorem source_gaussian_history_covariate_extension {E R S : Type*}
    [MeasurableSpace E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (η : Measure E) [SFinite η]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S)
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ((η.prod ((standardGaussianVector R).map
      (sourceMomentKernel_posSemidef γ Q s hG).sqrt.mulVec)).prod
        (gaussianReal 0 1)).map
      (fun z : (E × (R → ℝ)) × ℝ =>
        (z.1.1, appendGaussianRegression (sourceMomentRegression γ Q s)
          (Real.sqrt (sourceMomentVariance γ Q s)) (z.1.2, z.2))) =
      η.prod ((standardGaussianVector (Option R)).map hG.sqrt.mulVec) := by
  rw [gaussianRegressionAppend_covariate_product,
    source_gaussian_history_extension γ Q s hG hK]

end AmpLean
