import AmpLean.SourceNoiseComparison
import AmpLean.NormalizedAffineEnergy
import AmpLean.SourceInnovationKernelLaw

/-! The normalized, shifted square-root sampler has the original projected
source field kernel as its marginal on the selected histories. This is a joint
law identity, not an empirical row-law limit. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000
section StepKernel
variable {Θ D R S : Type*} [MeasurableSpace Θ]
  [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem measurable_normalizedAffineSample (m u : Θ → D → ℝ)
    (hm : Measurable m) (hu : Measurable u) :
    Measurable (fun θ => normalizedAffineSample (m θ) (u θ)) := by
  unfold normalizedAffineSample
  exact measurable_pi_lambda _ (fun i => ((measurable_pi_apply i).comp hm).add
    (measurable_const.mul ((measurable_pi_apply i).comp hu)))

theorem measurable_sourceReactionVector (σ : D → S) (q : Θ → Option R → D → ℝ)
    (hq : Measurable q) (b : Option R → R → S → ℝ) :
    Measurable (fun θ => sourceReactionVector σ (q θ) b) := by
  have hc : Continuous (fun q : Option R → D → ℝ => sourceReactionVector σ q b) := by
    unfold sourceReactionVector
    fun_prop
  exact hc.measurable.comp hq

theorem measurable_sourceCorrectedMean {p : ℕ} (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ)
    (w : Θ → R × D → ℝ) (hw : Measurable w) (b : Option R → R → S → ℝ) :
    Measurable (fun θ => sourceCorrectedMean σ (q θ) γ (w θ) b) := by
  have hOld : Measurable (fun θ => sourceResponseMatrix (fun r => q θ (some r))
      (fun u => γ (σ ∘ u))) :=
    (continuous_sourceResponseMatrix _).measurable.comp
      (measurable_pi_lambda _ (fun r => (measurable_pi_apply (some r)).comp hq))
  have hNew : Measurable (fun θ => sourceNewResponse (q θ) (fun u => γ (σ ∘ u))) := by
    unfold sourceNewResponse Matrix.submatrix
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun u =>
      (measurable_pi_apply u).comp ((measurable_pi_apply (none,i)).comp
        ((continuous_sourceResponseMatrix _).measurable.comp hq))))
  have hO := measurable_sourceReactionVector σ q hq b
  have hPast : Measurable (fun θ (li : R × D) => sourceReactionVector σ (q θ) b (some li.1) li.2) :=
    measurable_pi_lambda _ (fun li => (measurable_pi_apply li.2).comp
      ((measurable_pi_apply (some li.1)).comp hO))
  have h := (measurable_varying_matrix_mulVec _ _ hNew
    (measurable_varying_matrix_mulVec _ _ (measurable_gaussianRegression _ hOld)
      (hw.add hPast))).sub ((measurable_pi_apply none).comp hO)
  have he : (fun θ => sourceCorrectedMean σ (q θ) γ (w θ) b) =
      (fun θ => (sourceNewResponse (q θ) (fun u => γ (σ ∘ u))).mulVec
        ((gaussianRegression (sourceResponseMatrix (fun r => q θ (some r))
          (fun u => γ (σ ∘ u)))).mulVec
            (w θ + fun li => sourceReactionVector σ (q θ) b (some li.1) li.2)) -
          sourceReactionVector σ (q θ) b none) := by
    funext θ
    exact (sourceCorrectedMean_gaussianRegression σ (q θ) γ (w θ) b).symm
  rw [he]
  exact h

noncomputable def sourceNormalizedFieldSample {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (m g : D → ℝ) : D → ℝ :=
  normalizedAffineSample m (sourceRootNoise σ q γ g)

theorem measurable_sourceNormalizedFieldSample {p : ℕ} (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ)
    (m : Θ → D → ℝ) (hm : Measurable m) :
    Measurable (fun z : Θ × (D → ℝ) => sourceNormalizedFieldSample σ (q z.1) γ (m z.1) z.2) := by
  apply measurable_normalizedAffineSample _ _ (hm.comp measurable_fst)
  exact measurable_varying_matrix_mulVec _ _
    (measurable_totalPSDSqrt.comp
      ((measurable_sourceInnovationCovariance q hq (fun u => γ (σ ∘ u))).comp measurable_fst))
    measurable_snd

theorem source_normalized_field_gaussian_law {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (m : D → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun u => γ (σ ∘ u)))) :
    (standardGaussianVector (Fin p → D)).map
      (fun g => normalizedAffineSample m
        ((sourceNewResponse q (fun u => γ (σ ∘ u)) * gaussianResidual
          (sourceResponseMatrix (fun r => q (some r)) (fun u => γ (σ ∘ u)))).mulVec g)) =
      (standardGaussianVector D).map (sourceNormalizedFieldSample σ q γ m) := by
  have hm : Measurable (normalizedAffineSample m) :=
    measurable_normalizedAffineSample (fun _ => m) id measurable_const measurable_id
  have h := congrArg (fun μ : Measure (D → ℝ) => μ.map (normalizedAffineSample m))
    (sourceInnovation_gaussian_law q (fun u => γ (σ ∘ u)) hM)
  simpa only [Measure.map_map hm (measurable_matrix_mulVec _), Function.comp_def,
    sourceNormalizedFieldSample, sourceRootNoise] using h

noncomputable def sourceNormalizedFieldKernel {p : ℕ} (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ)
    (m : Θ → D → ℝ) (hm : Measurable m) : Kernel Θ (D → ℝ) :=
  historyMapKernel (sourceProjectedNoiseKernel q hq (fun u => γ (σ ∘ u)))
    (fun z => normalizedAffineSample (m z.1) z.2)
    (measurable_normalizedAffineSample _ _ (hm.comp measurable_fst) measurable_snd)

instance {p : ℕ} (σ : D → S) (q : Θ → Option R → D → ℝ) (hq : Measurable q)
    (γ : (Fin p → S) → ℝ) (m : Θ → D → ℝ) (hm : Measurable m) :
    IsMarkovKernel (sourceNormalizedFieldKernel σ q hq γ m hm) := by
  unfold sourceNormalizedFieldKernel
  infer_instance

theorem source_normalized_field_joint_law {p : ℕ}
    (ν : Measure Θ) [IsFiniteMeasure ν] (σ : D → S)
    (q : Θ → Option R → D → ℝ) (hq : Measurable q) (γ : (Fin p → S) → ℝ)
    (m : Θ → D → ℝ) (hm : Measurable m) (E : Set Θ) (hE : MeasurableSet E)
    (hM : ∀ θ ∈ E, IsUnit
      (sourceResponseCovariance (fun r => q θ (some r)) (fun u => γ (σ ∘ u)))) :
    ((ν.restrict E).prod (standardGaussianVector D)).map
      (fun z => (z.1,sourceNormalizedFieldSample σ (q z.1) γ (m z.1) z.2)) =
        (ν.restrict E) ⊗ₘ sourceNormalizedFieldKernel σ q hq γ m hm := by
  have hs := measurable_sourceNormalizedFieldSample σ q hq γ m hm
  rw [← Measure.compProd_const]
  rw [← historyMapKernel_compProd _ _ hs (ν.restrict E)]
  apply Measure.compProd_congr
  filter_upwards [ae_restrict_mem hE] with θ hθ
  rw [historyMapKernel_apply, sourceNormalizedFieldKernel, historyMapKernel_apply,
    sourceProjectedNoiseKernel_apply]
  have ha : Measurable (normalizedAffineSample (m θ)) :=
    measurable_normalizedAffineSample (fun _ => m θ) id measurable_const measurable_id
  rw [Measure.map_map ha (measurable_matrix_mulVec _)]
  exact (source_normalized_field_gaussian_law σ (q θ) γ (m θ) (hM θ hθ)).symm

end StepKernel
end AmpLean
