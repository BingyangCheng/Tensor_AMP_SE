import AmpLean.NativeRandomCovarianceJacobian
import AmpLean.NativeTrajectoryMoments
import AmpLean.NativeOracleConsistency

/-! Actual empirical coefficient limits from a native row law. In
particular, the covariance saved by the empirical AMP is random; its
convergence is derived from the preceding iterate moments before the
Jacobian and reaction limits are taken. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3200000

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField nativeAMPPath

theorem nativeStateReaction_randomCovariance_limit
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (α : ℕ → S → ℝ) (α₀ : S → ℝ)
    (hα : ∀ n, Tendsto (fun k => α k n) atTop (𝓝 (α₀ n)))
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z : (k : ℕ) → Sample k → NativeAMPState (I k) P)
    (ρ : (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : ∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) (ρ n))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (t : ℕ)
    (hf : ∀ n, t ≠ 0 → NativeRowMapRegular (f n (t-1)))
    (hK : ∀ n, ProbabilityLimit μ (fun k ω => ((z k ω).previousCovariance n).val)
      (nativeOracleSavedCovariance K t n).val) (n : S) :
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
      nativeAMPJacobian_randomCovariance_stateRow_limit μ A z m (ρ m) (hrow m) f K t (hf m) (hK m))
  simpa only [nativeAMPReaction, nativeModeReactionMap] using
    coreReactionMap_probability_limit μ (nativeModeCore C n) (fun k _ => α k n) (α₀ n)
    _ _ _ _ (probabilityLimit_deterministic μ _ _ (hα n)) hQ hJ

theorem nativeAMPPath_savedCovariance_limit
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (α : ℕ → S → ℝ) (hα : ∀ k n, 0 ≤ α k n)
    (α₀ : S → ℝ) (hlim : ∀ n, Tendsto (fun k => α k n) atTop (𝓝 (α₀ n)))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (H : (k : ℕ) → Sample k → NativeArrays (I k) P → NativeArrays (I k) P)
    (T : ℕ) (K : ℕ → (n : S) → NativeCovariance (P n))
    (ρ : ℕ → (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : ∀ t < T, ∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω) (nativeAMPPath C (α k) (hα k) f
        (A k ω) (X₀ k ω) (H k ω) t) n i) (ρ t n))
    (hmatch : ∀ t < T, ∀ n, (K t n).val = nativeModeCovarianceMap C α₀ n
      (fun m => nativeStateMoment (ρ t m) 2 2)) (t : ℕ) (ht : t ≤ T) (n : S) :
    ProbabilityLimit μ (fun k ω =>
      ((nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω) t).previousCovariance n).val)
      (nativeOracleSavedCovariance K t n).val := by
  cases t with
  | zero =>
      simp only [nativeAMPPath, nativeAMPInitial, nativeOracleSavedCovariance,
        if_pos rfl]
      change ProbabilityLimit μ (fun _ _ => (0 : EuclideanSpace ℝ (P n × P n))) 0
      exact probabilityLimit_deterministic μ (fun _ => (0 : EuclideanSpace ℝ (P n × P n))) 0
        tendsto_const_nhds
  | succ t =>
      have htT : t < T := by omega
      simp only [nativeAMPPath_saved_covariance, nativeOracleSavedCovariance, nativeEmpiricalCovariance]
      rw [hmatch t htT n]
      simpa [nativeStateArray] using nativeStateCoreMoment_probability_limit μ C α α₀ hlim A
        (fun k ω => nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω) t)
        (ρ t) (hrow t htT) 2 2 n

abbrev NativeStateCoefficientValues (P : Type*) [Fintype P] :=
  EuclideanSpace ℝ (P × P) × (EuclideanSpace ℝ (P × P) ×
    (EuclideanSpace ℝ (P × P) × EuclideanSpace ℝ (P × P)))

noncomputable def nativeAMPStateCoefficients
    {S : Type*} {I P : S → Type*} [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (t : ℕ) (z : NativeAMPState I P) (n : S) :
    NativeStateCoefficientValues (P n) :=
  (nativeOverlap (A n) (z.current n),
    (nativeModeCovarianceMap C α n (fun m => nativeOverlap (z.current m) (z.current m)),
      (nativeAMPJacobian f t z n,nativeAMPReaction C α f t z n)))

noncomputable def nativePopulationStateCoefficients
    {S : Type*} {P : S → Type*} [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (ρ : ℕ → (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n))) (t : ℕ) (n : S) :
    NativeStateCoefficientValues (P n) :=
  (nativeStateMoment (ρ t n) 0 2,
    ((K t n).val,(nativeStatePopulationJacobian f K t n (ρ t n),Ω t n)))

theorem nativeAMPPath_joint_state_coefficients
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (α : ℕ → S → ℝ) (hα : ∀ k n, 0 ≤ α k n)
    (α₀ : S → ℝ) (hlim : ∀ n, Tendsto (fun k => α k n) atTop (𝓝 (α₀ n)))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (H : (k : ℕ) → Sample k → NativeArrays (I k) P → NativeArrays (I k) P)
    (ρ : ℕ → (n : S) → Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : ∀ t < T, ∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω) (nativeAMPPath C (α k) (hα k) f
        (A k ω) (X₀ k ω) (H k ω) t) n i) (ρ t n))
    (hmatch : NativeOracleMomentMatch C α₀ f Θ Ω K ρ T) :
    ProbabilityLimit μ (fun k ω (q : Fin T × S) => nativeAMPStateCoefficients C (α k) f
      (A k ω) q.1 (nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω) q.1) q.2)
      (fun q : Fin T × S => nativePopulationStateCoefficients f K Ω ρ q.1 q.2) := by
  let z := fun k ω t => nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω) t
  have hsave (t : ℕ) (ht : t ≤ T) (n : S) :=
    nativeAMPPath_savedCovariance_limit μ C α hα α₀ hlim f A X₀ H T K ρ hrow
      (fun t ht n => (hmatch t ht n).2.1) t ht n
  apply probabilityLimit_pi_dependent
  rintro ⟨t,n⟩
  have hM : ProbabilityLimit μ (fun k ω => nativeOverlap (A k ω n) ((z k ω t).current n))
      (nativeStateMoment (ρ t n) 0 2) := by
    simpa [nativeStateArray] using
      nativeStateOverlap_probability_limit μ A (fun k ω => z k ω t) n (ρ t n) (hrow t t.isLt n) 0 2
  have hK : ProbabilityLimit μ (fun k ω => nativeModeCovarianceMap C (α k) n
      (fun m => nativeOverlap ((z k ω t).current m) ((z k ω t).current m))) (K t n).val := by
    rw [(hmatch t t.isLt n).2.1]
    simpa [nativeStateArray] using nativeStateCoreMoment_probability_limit μ C α α₀ hlim A
      (fun k ω => z k ω t) (ρ t) (hrow t t.isLt) 2 2 n
  have hJ := nativeAMPJacobian_randomCovariance_stateRow_limit μ A (fun k ω => z k ω t) n
    (ρ t n) (hrow t t.isLt n) f K t (fun _ => hf n (t-1) (by omega)) (hsave t t.isLt.le n)
  have hΩ : ProbabilityLimit μ (fun k ω => nativeAMPReaction C (α k) f t (z k ω t) n) (Ω t n) := by
    rw [(hmatch t t.isLt n).2.2]
    exact nativeStateReaction_randomCovariance_limit μ C α α₀ hlim A (fun k ω => z k ω t)
      (ρ t) (hrow t t.isLt) f K t (fun m _ => hf m (t-1) (by omega)) (hsave t t.isLt.le) n
  exact probabilityLimit_prod μ _ _ _ _ hM
    (probabilityLimit_prod μ _ _ _ _ hK (probabilityLimit_prod μ _ _ _ _ hJ hΩ))

end AmpLean
