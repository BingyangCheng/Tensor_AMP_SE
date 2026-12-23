import AmpLean.NativeEmpiricalCoefficientLimits

/-! One complete native history law yields the joint empirical M/K/J/Omega
family and every cross-time Q. The average Jacobian uses the covariance
actually saved by AMP, whose limit is derived from earlier iterate rows.
The uniform errors are norms of finite dependent families, so empty time
sets are allowed. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3200000

abbrev NativeHistoryCoefficientValues {S : Type*} (P : S → Type*)
    [Fintype S] [∀ n, Fintype (P n)] (T : ℕ) :=
  ((q : Fin T × S) → NativeStateCoefficientValues (P q.2)) ×
    ((q : (Fin (T+1) × Fin (T+1)) × S) → EuclideanSpace ℝ (P q.2 × P q.2))

noncomputable def nativeAMPHistoryCoefficients
    {S : Type*} {I P : S → Type*} [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (T : ℕ) (z : ℕ → NativeAMPState I P) :
    NativeHistoryCoefficientValues P T :=
  (fun q => nativeAMPStateCoefficients C α f A q.1 (z q.1) q.2,
    fun q => nativeOverlap ((z q.1.1).current q.2) ((z q.1.2).current q.2))

noncomputable def nativePopulationHistoryCoefficients
    {S : Type*} {P : S → Type*} [Fintype S]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n)) (T : ℕ)
    (ρ : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T))) :
    NativeHistoryCoefficientValues P T :=
  (fun q => nativePopulationStateCoefficients f K Ω
      (fun t n => (nativeTrajectoryStateLaw (ρ n) t).measure) q.1 q.2,
    fun q => nativeTrajectoryIterateMoment (ρ q.2).measure q.1.1 q.1.2)

noncomputable def nativeHistoryCoefficientError
    {S : Type*} {P : S → Type*} [Fintype S] [∀ n, Fintype (P n)] {T : ℕ}
    (X x : NativeHistoryCoefficientValues P T) : ℝ :=
  ‖fun q : Fin T × S => dist (X.1 q).1 (x.1 q).1‖ +
    ‖fun q : (Fin (T+1) × Fin (T+1)) × S => dist (X.2 q) (x.2 q)‖ +
    ‖fun q : Fin T × S => dist (X.1 q).2.1 (x.1 q).2.1‖ +
    ‖fun q : Fin T × S => dist (X.1 q).2.2.1 (x.1 q).2.2.1 +
      dist (X.1 q).2.2.2 (x.1 q).2.2.2‖

theorem continuous_nativeHistoryCoefficientError
    {S : Type*} {P : S → Type*} [Fintype S] [∀ n, Fintype (P n)] {T : ℕ}
    (x : NativeHistoryCoefficientValues P T) :
    Continuous (fun X => nativeHistoryCoefficientError X x) := by
  unfold nativeHistoryCoefficientError
  fun_prop

theorem nativeHistoryCoefficientError_self
    {S : Type*} {P : S → Type*} [Fintype S] [∀ n, Fintype (P n)] {T : ℕ}
    (x : NativeHistoryCoefficientValues P T) : nativeHistoryCoefficientError x x = 0 := by
  simp only [nativeHistoryCoefficientError, dist_self, add_zero,
    ← Pi.zero_def, norm_zero]

attribute [local irreducible] nativeAMPPath nativeAMPHistoryCoefficients
  nativePopulationHistoryCoefficients nativeAMPStateCoefficients nativePopulationStateCoefficients
  nativeTrajectoryStateLaw nativeTrajectoryStateProjection nativeTrajectoryIterateMoment

theorem nativeAMPHistory_joint_coefficients_of_wasserstein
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
    (ρ : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)))
    (hrow : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω)
        (nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω)) n T)) (ρ n)) 0)
    (hmatch : NativeOracleMomentMatch C α₀ f Θ Ω K
      (fun t n => (nativeTrajectoryStateLaw (ρ n) t).measure) T) :
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C (α k) f (A k ω) T
      (nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω)))
      (nativePopulationHistoryCoefficients f K Ω T ρ) := by
  let z := fun k ω => nativeAMPPath C (α k) (hα k) f (A k ω) (X₀ k ω) (H k ω)
  have hpl (n : S) : PseudoLipschitzTwoRowLimit μ
      (fun k ω => nativeTrajectoryRow (A k ω) (z k ω) n T) (ρ n).measure :=
    empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit μ _ (ρ n) (hrow n)
  have hstate : ∀ t < T, ∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω) (z k ω t) n i)
      (nativeTrajectoryStateLaw (ρ n) t).measure := by
    intro t ht n
    exact nativeState_row_limit_of_trajectory μ A z
      (fun k ω => nativeAMPPath_history_consistent C (α k) (hα k) f
        (A k ω) (X₀ k ω) (H k ω)) n T t ht.le (ρ n) (hpl n)
  have hcoeff := nativeAMPPath_joint_state_coefficients μ C α hα α₀ hlim f T hf Θ Ω K
    A X₀ H (fun t n => (nativeTrajectoryStateLaw (ρ n) t).measure) hstate hmatch
  have hQ : ProbabilityLimit μ
      (fun k ω (q : (Fin (T+1) × Fin (T+1)) × S) =>
        nativeOverlap ((z k ω q.1.1).current q.2) ((z k ω q.1.2).current q.2))
      (fun q : (Fin (T+1) × Fin (T+1)) × S =>
        nativeTrajectoryIterateMoment (ρ q.2).measure q.1.1 q.1.2) := by
    apply probabilityLimit_pi_dependent
    intro q
    exact nativeTrajectoryIterateOverlap_limit μ A z q.2 T (ρ q.2).measure
      (hpl q.2) q.1.1 q.1.2
  simpa only [nativeAMPHistoryCoefficients, nativePopulationHistoryCoefficients] using
    probabilityLimit_prod μ _ _ _ _ hcoeff hQ

theorem nativeHistoryCoefficientError_probability_limit
    {Sample : ℕ → Type*} {S : Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [∀ n, Fintype (P n)] {T : ℕ}
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (X : (k : ℕ) → Sample k → NativeHistoryCoefficientValues P T)
    (x : NativeHistoryCoefficientValues P T) (h : ProbabilityLimit μ X x) :
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError (X k ω) x) 0 := by
  simpa only [nativeHistoryCoefficientError_self] using
    probabilityLimit_continuousAt μ X x h (fun X => nativeHistoryCoefficientError X x)
      (continuous_nativeHistoryCoefficientError x).continuousAt

end AmpLean
