import AmpLean.NativePopulationCoefficientConsistency

/-! The native population is constructed through a specified finite horizon
from its planted--initial laws and the original row-map regularity. The
covariance and coefficient invariants are proved from the empty base stage. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2200000

section Construction
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ)) [∀ n, IsProbabilityMeasure (η n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n)) (hα : ∀ n, 0 ≤ α n)
    (T : ℕ) (hf : ∀ n r, r < T → NativeRowMapRegular (f n r))

noncomputable def nativePopulationStageUpTo :
    (t : ℕ) → (ht : t ≤ T) → NativePopulationStage P t
  | 0, _ => nativePopulationEmpty P
  | t+1, ht => nativePopulationStep C α η f
      (nativePopulationStageUpTo t (by omega)) hη (fun n r hr => hf n r (by omega)) hα

theorem nativePopulationStageUpTo_zero :
    nativePopulationStageUpTo C α η f hη hα T hf 0 (Nat.zero_le T) = nativePopulationEmpty P := rfl

theorem nativePopulationStageUpTo_succ (t : ℕ) (ht : t+1 ≤ T) :
    nativePopulationStageUpTo C α η f hη hα T hf (t+1) ht =
      nativePopulationStep C α η f (nativePopulationStageUpTo C α η f hη hα T hf t (by omega))
        hη (fun n r hr => hf n r (by omega)) hα := rfl

attribute [local irreducible] nativePopulationStageUpTo nativePopulationStep

theorem nativePopulationStageUpTo_consistent (t : ℕ) (ht : t ≤ T) :
    NativePopulationCovarianceConsistent C α η f (nativePopulationStageUpTo C α η f hη hα T hf t ht) ∧
    NativePopulationCoefficientConsistent C α η f (nativePopulationStageUpTo C α η f hη hα T hf t ht) := by
  induction t with
  | zero =>
      rw [nativePopulationStageUpTo_zero]
      exact ⟨nativePopulationEmpty_covariance_consistent C α η f,
        nativePopulationEmpty_coefficient_consistent C α η f⟩
  | succ t ih =>
      rw [nativePopulationStageUpTo_succ]
      obtain ⟨hc,hk⟩ := ih (by omega)
      exact ⟨nativePopulationStep_covariance_consistent C α η f hη _ _ hα hc,
        nativePopulationStep_coefficient_consistent C α η f hη _ _ hα hc hk⟩

theorem nativePopulationStageUpTo_rowLaw_prefix (t : ℕ) (ht : t+1 ≤ T) (n : S) :
    (euclideanGaussianRowLaw (η n)
        ((nativePopulationStageUpTo C α η f hη hα T hf (t+1) ht).factor n)).map (nativePopulationRestrict t) =
      euclideanGaussianRowLaw (η n)
        ((nativePopulationStageUpTo C α η f hη hα T hf t (by omega)).factor n) := by
  rw [nativePopulationStageUpTo_succ]
  exact nativePopulationStep_rowLaw_prefix C α η f hη _ _ hα
    (nativePopulationStageUpTo_consistent C α η f hη hα T hf t (by omega)).1 n

theorem nativePopulationStageUpTo_mean_moment (s : Fin T) (n : S) :
    (nativePopulationStageUpTo C α η f hη hα T hf T le_rfl).mean s.val n =
      nativeModeCovarianceMap C α n
        (nativePopulationSignalMomentAt η f (nativePopulationStageUpTo C α η f hη hα T hf T le_rfl) s.castSucc) :=
  ((nativePopulationStageUpTo_consistent C α η f hη hα T hf T le_rfl).2 s n).1

theorem nativePopulationStageUpTo_covariance_moment (s : Fin T) (n : S) :
    ((nativePopulationStageUpTo C α η f hη hα T hf T le_rfl).covarianceInput s.val n).val =
      nativeModeCovarianceMap C α n (fun m => matrixEuclidean (fun p q =>
        nativePopulationIterateGram η f (nativePopulationStageUpTo C α η f hη hα T hf T le_rfl) m
          (s.castSucc,p) (s.castSucc,q))) :=
  ((nativePopulationStageUpTo_consistent C α η f hη hα T hf T le_rfl).2 s n).2

end Construction
end AmpLean
