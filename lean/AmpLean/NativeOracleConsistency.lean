import AmpLean.NativeOracleCoefficientLimits
import AmpLean.NativeOracleCouplingTail

/-! Oracle row laws imply joint coefficient consistency. The matching
identities specify the moments of the proposed row laws; no empirical
coefficient or Jacobian convergence is assumed. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3200000

def NativeOracleMomentMatch {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (ρ : ℕ → (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n))) (T : ℕ) : Prop :=
  ∀ t < T, ∀ n,
    Θ t n = nativeModeCovarianceMap C α n (fun m => nativeStateMoment (ρ t m) 0 2) ∧
    (K t n).val = nativeModeCovarianceMap C α n (fun m => nativeStateMoment (ρ t m) 2 2) ∧
    Ω t n = nativeModeReactionMap C α n (fun m => nativeStateMoment (ρ t m) 1 2)
      (fun m => nativeStatePopulationJacobian f K t m (ρ t m))

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField nativeOraclePath

theorem nativeOracleCoefficientResidual_of_row_law
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (α : ℕ → S → ℝ) (α₀ : S → ℝ)
    (hα : ∀ n, Tendsto (fun k => α k n) atTop (𝓝 (α₀ n)))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (H : (k : ℕ) → Sample k → NativeArrays (I k) P → NativeArrays (I k) P)
    (ρ : ℕ → (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : ∀ t < T, ∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω) (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (H k ω) t) n i)
      (ρ t n))
    (hmatch : NativeOracleMomentMatch C α₀ f Θ Ω K ρ T) :
    ∀ ε > 0, Tendsto (fun k => (μ k).real {ω | ∃ t < T,
      ¬ NativeOracleCoefficientResidual C (α k) f Θ Ω K (A k ω) t
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (H k ω) t) ε}) atTop (𝓝 0) := by
  let z := fun k ω t => nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (H k ω) t
  let E := fun q : Fin T × S => EuclideanSpace ℝ (P q.2 × P q.2) ×
    (EuclideanSpace ℝ (P q.2 × P q.2) × EuclideanSpace ℝ (P q.2 × P q.2))
  let X : (k : ℕ) → Sample k → (q : Fin T × S) → E q := fun k ω q =>
    (nativeModeCovarianceMap C (α k) q.2 (fun m => nativeOverlap (A k ω m) ((z k ω q.1).current m)),
      (nativeModeCovarianceMap C (α k) q.2 (fun m =>
        nativeOverlap ((z k ω q.1).current m) ((z k ω q.1).current m)),
        nativeAMPReaction C (α k) f q.1 (z k ω q.1) q.2))
  let x : (q : Fin T × S) → E q := fun q => (Θ q.1 q.2,((K q.1 q.2).val,Ω q.1 q.2))
  have hx : ProbabilityLimit μ X x := by
    apply probabilityLimit_pi_dependent
    rintro ⟨t,n⟩
    have hM : ProbabilityLimit μ
        (fun k ω => nativeModeCovarianceMap C (α k) n (fun m => nativeOverlap (A k ω m) ((z k ω t).current m)))
        (Θ t n) := by
      rw [(hmatch t t.isLt n).1]
      simpa [nativeStateArray] using nativeStateCoreMoment_probability_limit μ C α α₀ hα A
        (fun k ω => z k ω t) (ρ t) (hrow t t.isLt) 0 2 n
    have hK : ProbabilityLimit μ
        (fun k ω => nativeModeCovarianceMap C (α k) n (fun m =>
          nativeOverlap ((z k ω t).current m) ((z k ω t).current m)))
        (K t n).val := by
      rw [(hmatch t t.isLt n).2.1]
      simpa [nativeStateArray] using nativeStateCoreMoment_probability_limit μ C α α₀ hα A
        (fun k ω => z k ω t) (ρ t) (hrow t t.isLt) 2 2 n
    have hΩ : ProbabilityLimit μ (fun k ω => nativeAMPReaction C (α k) f t (z k ω t) n) (Ω t n) := by
      rw [(hmatch t t.isLt n).2.2]
      exact nativeStateReaction_probability_limit μ C α α₀ hα A (fun k ω => z k ω t)
        (ρ t) (hrow t t.isLt) f K t (fun m _ => hf m (t-1) (by omega))
        (fun k ω m => nativeOraclePath_covariance_before f Θ Ω K (A k ω) (X₀ k ω) (H k ω) t m) n
    exact probabilityLimit_prod μ _ _ _ _ hM (probabilityLimit_prod μ _ _ _ _ hK hΩ)
  intro ε hε
  apply squeeze_zero (fun k => measureReal_nonneg) _ (hx ε hε)
  intro k
  apply measureReal_mono
  rintro ω ⟨t,ht,hbad⟩
  by_contra hn
  have hd : dist (X k ω) x < ε := lt_of_not_ge hn
  apply hbad
  intro n
  have h := (dist_pi_lt_iff hε).mp hd (⟨t,ht⟩,n)
  change max (dist _ _) (max (dist _ _) (dist _ _)) < ε at h
  rcases max_lt_iff.mp h with ⟨hM,hrest⟩
  rcases max_lt_iff.mp hrest with ⟨hK,hΩ⟩
  exact ⟨(by simpa only [dist_eq_norm] using hM.le),
    (by simpa only [dist_eq_norm] using hK.le),
    (by simpa only [dist_eq_norm] using hΩ.le)⟩
  all_goals finiteness

end AmpLean
