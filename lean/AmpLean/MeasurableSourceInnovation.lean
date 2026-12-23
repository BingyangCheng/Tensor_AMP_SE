import AmpLean.FiniteSourceInnovationCoupling
import AmpLean.GaussianHistoryCoupling

/-! Measurability and Gaussian-law identification for the actual source
innovation covariance, not an arbitrary auxiliary covariance matrix. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 800000
section MeasurableSource
variable {Θ D R S : Type*} [MeasurableSpace Θ]
  [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem continuous_sourceResponseMatrix {H : Type*} [Fintype H]
    {p : ℕ} (γ : (Fin p → D) → ℝ) :
    Continuous (fun q : H → D → ℝ => sourceResponseMatrix q γ) := by
  unfold sourceResponseMatrix
  fun_prop

theorem measurable_sourceInnovationCovariance {p : ℕ}
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → D) → ℝ) :
    Measurable (fun θ => sourceInnovationCovariance (q θ) γ) := by
  have hOld : Measurable (fun θ => sourceResponseMatrix (fun r => q θ (some r)) γ) := by
    have hqOld : Measurable (fun θ => fun r : R => q θ (some r)) :=
      measurable_pi_lambda _ (fun r => (measurable_pi_apply (some r)).comp hq)
    exact (continuous_sourceResponseMatrix (H := R) γ).measurable.comp hqOld
  have hNew : Measurable (fun θ => sourceNewResponse (q θ) γ) := by
    unfold sourceNewResponse Matrix.submatrix
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun w =>
      (measurable_pi_apply w).comp ((measurable_pi_apply (none,i)).comp
        ((continuous_sourceResponseMatrix (H := Option R) γ).measurable.comp hq))))
  have hCross := measurable_matrix_product _ _ hOld (measurable_matrix_transpose _ hNew)
  unfold sourceInnovationCovariance sourceNewSelf sourceNewCross sourceResponseCovariance
  exact (measurable_matrix_product _ _ hNew (measurable_matrix_transpose _ hNew)).sub
    (measurable_matrix_product _ _
      (measurable_matrix_product _ _ (measurable_matrix_transpose _ hCross)
        (measurable_matrix_inverse _
          (measurable_matrix_product _ _ hOld (measurable_matrix_transpose _ hOld)))) hCross)

theorem measurable_sourceInnovationVariance {p : ℕ} (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ) :
    Measurable (fun θ => fun s => sourceInnovationVariance σ (q θ) γ s) := by
  have hInner (r t : Option R) : Continuous (fun q : Option R → D → ℝ =>
      speciesQueryOverlap σ q r t) := by
    apply continuous_pi
    intro s
    unfold speciesQueryOverlap speciesInner
    apply continuous_finset_sum
    intro i hi
    split_ifs <;> fun_prop
  have hGrad : Continuous (fun x : S → ℝ => fun s => speciesCovarianceGradient γ x s) := by
    unfold speciesCovarianceGradient
    fun_prop
  have hPoly : Continuous (fun q : Option R → D → ℝ =>
      fun r t s => speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) s) :=
    continuous_pi (fun r => continuous_pi (fun t => hGrad.comp (hInner r t)))
  have hK (s : S) : Measurable (fun θ => sourceHistoryKernel σ (q θ) γ s) := by
    unfold sourceHistoryKernel
    exact measurable_pi_lambda _ (fun r => measurable_pi_lambda _ (fun t =>
      (measurable_pi_apply s).comp ((measurable_pi_apply (some t)).comp
        ((measurable_pi_apply (some r)).comp (hPoly.measurable.comp hq)))))
  have hg (s : S) : Measurable (fun θ => sourceNewKernel σ (q θ) γ s) := by
    unfold sourceNewKernel
    exact measurable_pi_lambda _ (fun r =>
      (measurable_pi_apply s).comp ((measurable_pi_apply none).comp
        ((measurable_pi_apply (some r)).comp (hPoly.measurable.comp hq))))
  apply measurable_pi_lambda
  intro s
  have hbeta := measurable_varying_matrix_mulVec _ _ (measurable_matrix_inverse _ (hK s)) (hg s)
  have hgg : Measurable (fun θ => dotProduct (sourceNewKernel σ (q θ) γ s)
      (sourceNewRegression σ (q θ) γ s)) := by
    unfold dotProduct
    exact Finset.measurable_sum _ (fun r _ =>
      ((measurable_pi_apply r).comp (hg s)).mul ((measurable_pi_apply r).comp hbeta))
  exact ((measurable_pi_apply s).comp ((measurable_pi_apply none).comp
    ((measurable_pi_apply none).comp (hPoly.measurable.comp hq)))).sub hgg

theorem measurable_sourceInnovationDiagonal {p : ℕ} (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ) :
    Measurable (fun θ => Matrix.diagonal (fun i => sourceInnovationVariance σ (q θ) γ (σ i))) := by
  have hv := measurable_sourceInnovationVariance σ q hq γ
  unfold Matrix.diagonal
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  by_cases hij : i = j
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    exact (measurable_pi_apply (σ j)).comp hv
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    exact measurable_const

/-- The original projected tensor noise and the square-root construction have
the same full vector law; matching covariance alone is not left as a premise. -/
theorem sourceInnovation_gaussian_law {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) γ)) :
    (standardGaussianVector (Fin p → D)).map
      (sourceNewResponse q γ * gaussianResidual
        (sourceResponseMatrix (fun r => q (some r)) γ)).mulVec =
    (standardGaussianVector D).map (totalPSDSqrt (sourceInnovationCovariance q γ)).mulVec := by
  apply gaussian_linear_image_eq_psd_sqrt _ _ (sourceInnovationCovariance_posSemidef q γ hM)
  rw [gaussian_innovation_schur _ _ hM]
  simp only [sourceInnovationCovariance, sourceNewSelf, sourceNewCross,
    sourceResponseCovariance, Matrix.transpose_mul, Matrix.transpose_transpose]

end MeasurableSource
end AmpLean
