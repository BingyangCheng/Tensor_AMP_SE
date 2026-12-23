import AmpLean.NativePopulationStateMoments
import AmpLean.NativeOracleConsistency

/-! The native covariance and mean construction supplies the moment match
required by oracle-to-empirical transfer. The reaction is the core derivative
applied to the actual population field Jacobian. No empirical row-law limit
or population moment-matching premise is used in the constructed result. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2200000
attribute [local irreducible] nativePopulationStageUpTo nativePopulationStep
  nativeModeCovarianceMap nativeModeReactionMap coreCovarianceMap coreReactionMap

section Matching
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ)) [∀ n, IsProbabilityMeasure (η n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    {T : ℕ} (z : NativePopulationStage P T)
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n))
    (hf : ∀ n s, s < T → NativeRowMapRegular (f n s))

noncomputable def nativePopulationReactionMatrices (t : ℕ) (n : S) : EuclideanSpace ℝ (P n × P n) :=
  nativeModeReactionMap C α n
    (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf t m) 1 2)
    (fun m => nativeStatePopulationJacobian f z.covarianceInput t m (nativePopulationStateLaws η f z hη hf t m))

theorem nativePopulationMomentMatch_of_consistent
    (hz : NativePopulationCoefficientConsistent C α η f z) :
    NativeOracleMomentMatch C α f z.mean (nativePopulationReactionMatrices C α η f z hη hf)
      z.covarianceInput (nativePopulationStateLaws η f z hη hf) T := by
  intro t ht n
  let s : Fin T := ⟨t,ht⟩
  have hM : (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf t m) 0 2) =
      nativePopulationSignalMomentAt η f z s.castSucc := by
    funext m
    exact nativePopulationStateMoment_signal η f z hη hf m t (Nat.le_of_lt ht)
  have hQ : (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf t m) 2 2) =
      (fun m => matrixEuclidean (fun p q => nativePopulationIterateGram η f z m (s.castSucc,p) (s.castSucc,q))) := by
    funext m
    exact nativePopulationStateMoment_iterate η f z hη hf m t (Nat.le_of_lt ht)
  rw [hM,hQ]
  exact ⟨(hz s n).1,(hz s n).2,rfl⟩

theorem nativeConstructedPopulation_moment_match (hα : ∀ n, 0 ≤ α n) :
    let w := nativePopulationStageUpTo C α η f hη hα T hf T le_rfl;
    NativeOracleMomentMatch C α f w.mean (nativePopulationReactionMatrices C α η f w hη hf)
      w.covarianceInput (nativePopulationStateLaws η f w hη hf) T := by
  dsimp only
  exact nativePopulationMomentMatch_of_consistent C α η f _ hη hf
    (nativePopulationStageUpTo_consistent C α η f hη hα T hf T le_rfl).2

end Matching
end AmpLean
