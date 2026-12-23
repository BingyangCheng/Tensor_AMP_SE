import AmpLean.NativePopulationMomentMatch
import AmpLean.NativePopulationStaticLaw

/-! The native SE target is constructed directly from the original
Euclidean planted--initial laws. Second moments, PSD covariance inputs,
and the complete population moment match are internally discharged. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2400000

section Original
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (η : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))

noncomputable def nativeOriginalPopulationStage : NativePopulationStage P T :=
  nativePopulationStageUpTo C α (fun n => nativePopulationStaticLaw (η n)) f
    (fun n => nativePopulationStaticLaw_integrable (η n)) hα T hf T le_rfl

noncomputable def nativeOriginalPopulationTrajectoryLaw (n : S) :
    SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)) :=
  nativePopulationTrajectoryLaw (fun n => nativePopulationStaticLaw (η n)) f
    (nativeOriginalPopulationStage C α hα η f T hf)
    (fun n => nativePopulationStaticLaw_integrable (η n)) hf n

noncomputable def nativeOriginalPopulationReaction : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n) :=
  nativePopulationReactionMatrices C α (fun n => nativePopulationStaticLaw (η n)) f
    (nativeOriginalPopulationStage C α hα η f T hf)
    (fun n => nativePopulationStaticLaw_integrable (η n)) hf

theorem nativeOriginalPopulation_moment_match :
    let w := nativeOriginalPopulationStage C α hα η f T hf;
    NativeOracleMomentMatch C α f w.mean (nativeOriginalPopulationReaction C α hα η f T hf)
      w.covarianceInput (fun t n => (nativeTrajectoryStateLaw
        (nativeOriginalPopulationTrajectoryLaw C α hα η f T hf n) t).measure) T := by
  simpa only [nativeOriginalPopulationStage,nativeOriginalPopulationReaction,
    nativeOriginalPopulationTrajectoryLaw,nativePopulationStateLaws] using
      nativeConstructedPopulation_moment_match C α (fun n => nativePopulationStaticLaw (η n)) f
        (fun n => nativePopulationStaticLaw_integrable (η n)) hf hα

end Original
end AmpLean
