import AmpLean.NativeJacobianRowLimit
import AmpLean.ProbabilityPullback

/-! The oracle state row law determines every coefficient used in the
empirical/oracle comparison: signal and iterate moments and the average
of the actual field Jacobian. Fixed heterogeneous channel dimensions are
handled through dependent finite products. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3000000

section Limits
variable {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]

omit [∀ n, DecidableEq (P n)] in
theorem nativeStateCoreMoment_probability_limit
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (α : ℕ → S → ℝ) (α₀ : S → ℝ)
    (hα : ∀ n, Tendsto (fun k => α k n) atTop (𝓝 (α₀ n)))
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z : (k : ℕ) → Sample k → NativeAMPState (I k) P)
    (ρ : (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : ∀ n, PseudoLipschitzTwoRowLimit μ (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) (ρ n))
    (r s : Fin 4) (n : S) :
    ProbabilityLimit μ (fun k ω => nativeModeCovarianceMap C (α k) n
      (fun m => nativeOverlap (nativeStateArray (A k ω) (z k ω) m r)
        (nativeStateArray (A k ω) (z k ω) m s)))
      (nativeModeCovarianceMap C α₀ n (fun m => nativeStateMoment (ρ m) r s)) := by
  exact coreCovarianceMap_probability_limit μ (nativeModeCore C n) (fun k _ => α k n) (α₀ n)
    (fun k ω (m : {m : S // m ≠ n}) => nativeOverlap
      (nativeStateArray (A k ω) (z k ω) m r) (nativeStateArray (A k ω) (z k ω) m s))
    (fun m : {m : S // m ≠ n} => nativeStateMoment (ρ m) r s)
    (probabilityLimit_deterministic μ _ _ (hα n))
    (probabilityLimit_pi_dependent μ _ _ (fun m =>
      nativeStateOverlap_probability_limit μ A z m (ρ m) (hrow m) r s))

theorem nativeStateReaction_probability_limit
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (α : ℕ → S → ℝ) (α₀ : S → ℝ)
    (hα : ∀ n, Tendsto (fun k => α k n) atTop (𝓝 (α₀ n)))
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z : (k : ℕ) → Sample k → NativeAMPState (I k) P)
    (ρ : (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : ∀ n, PseudoLipschitzTwoRowLimit μ (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) (ρ n))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (t : ℕ)
    (hf : ∀ n, t ≠ 0 → NativeRowMapRegular (f n (t-1)))
    (hK : ∀ k ω n, (z k ω).previousCovariance n = nativeOracleSavedCovariance K t n) (n : S) :
    ProbabilityLimit μ (fun k ω => nativeAMPReaction C (α k) f t (z k ω) n)
      (nativeModeReactionMap C α₀ n (fun m => nativeStateMoment (ρ m) 1 2)
        (fun m => nativeStatePopulationJacobian f K t m (ρ m))) := by
  have hQ : ProbabilityLimit μ (fun k ω (m : {m : S // m ≠ n}) =>
      nativeOverlap ((z k ω).previous m) ((z k ω).current m))
      (fun m : {m : S // m ≠ n} => nativeStateMoment (ρ m) 1 2) := by
    apply probabilityLimit_pi_dependent
    intro m
    simpa [nativeStateArray] using
      nativeStateOverlap_probability_limit μ A z m (ρ m) (hrow m) 1 2
  have hJ : ProbabilityLimit μ (fun k ω (m : {m : S // m ≠ n}) =>
      nativeAMPJacobian f t (z k ω) m)
      (fun m : {m : S // m ≠ n} => nativeStatePopulationJacobian f K t m (ρ m)) :=
    probabilityLimit_pi_dependent μ _ _ (fun m =>
      nativeAMPJacobian_stateRow_limit μ A z m (ρ m) (hrow m) f K t (hf m) (fun k ω => hK k ω m))
  exact coreReactionMap_probability_limit μ (nativeModeCore C n) (fun k _ => α k n) (α₀ n)
    _ _ _ _ (probabilityLimit_deterministic μ _ _ (hα n)) hQ hJ

end Limits
end AmpLean
