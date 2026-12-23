import AmpLean.SourceHistoryInnovationCoupling

/-! Identification of the coupling's first marginal with the projected source
noise kernel, also after restriction to a measurable history event. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000
section InnovationKernelLaw
variable {Θ D R S : Type*} [MeasurableSpace Θ]
  [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem measurable_sourceInnovationFactor {p : ℕ}
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → D) → ℝ) :
    Measurable (fun θ => sourceNewResponse (q θ) γ * gaussianResidual
      (sourceResponseMatrix (fun r => q θ (some r)) γ)) := by
  have hOld : Measurable (fun θ => sourceResponseMatrix (fun r => q θ (some r)) γ) := by
    have hqOld : Measurable (fun θ => fun r : R => q θ (some r)) :=
      measurable_pi_lambda _ (fun r => (measurable_pi_apply (some r)).comp hq)
    exact (continuous_sourceResponseMatrix (H := R) γ).measurable.comp hqOld
  have hNew : Measurable (fun θ => sourceNewResponse (q θ) γ) := by
    unfold sourceNewResponse Matrix.submatrix
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun w =>
      (measurable_pi_apply w).comp ((measurable_pi_apply (none,i)).comp
        ((continuous_sourceResponseMatrix (H := Option R) γ).measurable.comp hq))))
  apply measurable_matrix_product _ _ hNew
  exact measurable_const.sub (measurable_matrix_product _ _
    (measurable_gaussianRegression _ hOld) hOld)

noncomputable def sourceProjectedNoiseKernel {p : ℕ}
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → D) → ℝ) :
    Kernel Θ (D → ℝ) :=
  historyMapKernel (Kernel.const Θ (standardGaussianVector (Fin p → D)))
    (fun θg => (sourceNewResponse (q θg.1) γ * gaussianResidual
      (sourceResponseMatrix (fun r => q θg.1 (some r)) γ)).mulVec θg.2)
    (measurable_varying_matrix_mulVec _ _
      ((measurable_sourceInnovationFactor q hq γ).comp measurable_fst) measurable_snd)

instance {p : ℕ} (q : Θ → Option R → D → ℝ) (hq : Measurable q)
    (γ : (Fin p → D) → ℝ) : IsMarkovKernel (sourceProjectedNoiseKernel q hq γ) := by
  unfold sourceProjectedNoiseKernel
  infer_instance

theorem sourceProjectedNoiseKernel_apply {p : ℕ}
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → D) → ℝ) (θ : Θ) :
    sourceProjectedNoiseKernel q hq γ θ = (standardGaussianVector (Fin p → D)).map
      (sourceNewResponse (q θ) γ * gaussianResidual
        (sourceResponseMatrix (fun r => q θ (some r)) γ)).mulVec := by
  exact historyMapKernel_apply _ _ _ θ

/-- The principal-root kernel has the full projected source-noise law at each
nondegenerate history, not just the same covariance. -/
theorem sourceProjectedNoiseKernel_eq_psd {p : ℕ}
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → D) → ℝ)
    (θ : Θ) (hM : IsUnit (sourceResponseCovariance (fun r => q θ (some r)) γ)) :
    sourceProjectedNoiseKernel q hq γ θ =
      affineGaussianKernel (fun _ => 0)
        (fun θ => totalPSDSqrt (sourceInnovationCovariance (q θ) γ))
        measurable_const (measurable_totalPSDSqrt.comp (measurable_sourceInnovationCovariance q hq γ)) θ := by
  rw [sourceProjectedNoiseKernel_apply, affineGaussianKernel_apply]
  simpa only [zero_add] using sourceInnovation_gaussian_law (q θ) γ hM

/-- The coupled first marginal is the original conditional innovation kernel
on the restricted history law. The comparison variance is the actual species
Schur variance. No assertion is made outside the selected event. -/
theorem source_coupling_projected_marginal {p : ℕ}
    (ν : Measure Θ) [IsFiniteMeasure ν] (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ)
    (E : Set Θ) (hE : MeasurableSet E)
    (hM : ∀ θ ∈ E, IsUnit (sourceResponseCovariance (fun r => q θ (some r)) (fun w => γ (σ ∘ w)))) :
    let A := fun θ => sourceInnovationCovariance (q θ) (fun w => γ (σ ∘ w))
    let V := fun θ => Matrix.diagonal (fun i => sourceInnovationVariance σ (q θ) γ (σ i))
    let hA := measurable_sourceInnovationCovariance q hq (fun w => γ (σ ∘ w))
    let hV := measurable_sourceInnovationDiagonal σ q hq γ
    (((ν.restrict E) ⊗ₘ psdHistoryCouplingKernel A V hA hV).map
      (fun θxy => (θxy.1, θxy.2.1))) =
      (ν.restrict E) ⊗ₘ sourceProjectedNoiseKernel q hq (fun w => γ (σ ∘ w)) := by
  dsimp only
  let κ := psdHistoryCouplingKernel
    (fun θ => sourceInnovationCovariance (q θ) (fun w => γ (σ ∘ w)))
    (fun θ => Matrix.diagonal (fun i => sourceInnovationVariance σ (q θ) γ (σ i)))
    (measurable_sourceInnovationCovariance q hq (fun w => γ (σ ∘ w)))
    (measurable_sourceInnovationDiagonal σ q hq γ)
  refine (historyMapKernel_compProd κ
    (fun θxy : Θ × ((D → ℝ) × (D → ℝ)) => θxy.2.1)
    measurable_snd.fst (ν.restrict E)).symm.trans ?_
  apply Measure.compProd_congr
  filter_upwards [ae_restrict_mem hE] with θ hθ
  dsimp only [κ]
  rw [historyMapKernel_apply, psdHistoryCouplingKernel_apply, sourceProjectedNoiseKernel_apply,
    Measure.map_map measurable_fst
      ((measurable_matrix_mulVec _).prodMk (measurable_matrix_mulVec _))]
  simpa only [Function.comp_def] using
    (sourceInnovation_gaussian_law (q θ) (fun w => γ (σ ∘ w)) (hM θ hθ)).symm

end InnovationKernelLaw
end AmpLean
