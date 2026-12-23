import AmpLean.NativeAMPHistoryTransfer
import AmpLean.NativeHistoryCoefficientLimits

/-! The finite oracle's joint history law and its deterministic moment
identities imply the empirical AMP history law and joint M/Q/K/J/Omega limits.
`NativeOriginalOracleWasserstein` provides the fixed-interaction oracle law.
`NativeOracleInteractionTransfer` restores the finite interaction scale. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3200000
universe u

attribute [local irreducible] nativeAMPPath nativeOraclePath nativeModeGaussianField
  nativeAMPHistoryCoefficients nativePopulationHistoryCoefficients nativeTrajectoryStateLaw

theorem nativeAMP_joint_history_and_coefficients_of_oracle
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type u} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (α₀ : S → ℝ) (hlim : ∀ n, Tendsto
      (fun k => nativeFiniteScale (I := I k) (ν k) n) atTop (𝓝 (α₀ n)))
    (a Z : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hα : ∀ k n, |nativeFiniteScale (I := I k) (ν k) n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeSpectralRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : S) → I k n) → ℝ)
    (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : S) → I k n))
    (hscale : ∀ k n, nativeGaussianFieldThreshold (I₀ := I k n)
      (I := fun m : {m : S // m ≠ n} => I k m) (nativeModeCore C n) (ν k) ≤ Z)
    (hdim : ∀ n, Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop)
    (η : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow
        (nativeJoinedInitialization (A k ω n) (X₀ k ω n)) i)) (η n)) 0)
    (ρ : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)))
    (hrow : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω)
          (nativeModeGaussianField C (ν k) (G k ω))) n T)) (ρ n)) 0)
    (hmatch : NativeOracleMomentMatch C α₀ f Θ Ω K
      (fun t n => (nativeTrajectoryStateLaw (ρ n) t).measure) T) :
    let z := fun k ω => nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
      (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
      (nativeModeGaussianField C (ν k) (G k ω))
    let x := nativePopulationHistoryCoefficients f K Ω T ρ
    (∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω) (z k ω) n T)) (ρ n)) 0) ∧
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (nativeFiniteScale (I := I k) (ν k)) f (A k ω) T (z k ω)) x ∧
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (nativeFiniteScale (I := I k) (ν k)) f
        (A k ω) T (z k ω)) x) 0 := by
  let z := fun k ω => nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
    (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
    (nativeModeGaussianField C (ν k) (G k ω))
  let x := nativePopulationHistoryCoefficients f K Ω T ρ
  have hactual := nativeAMP_trajectory_wasserstein_of_oracle μ C ν hν α₀ hlim a Z ha hZ hα
    f T hf Θ Ω K A X₀ G hG hlaw hscale hdim η hinit ρ hrow hmatch
  have hcoeff : ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (nativeFiniteScale (I := I k) (ν k)) f (A k ω) T (z k ω)) x :=
    nativeAMPHistory_joint_coefficients_of_wasserstein μ C
      (fun k => nativeFiniteScale (I := I k) (ν k))
      (fun k => nativeFiniteScale_nonneg (ν k) (hν k)) α₀ hlim f T
      (fun n t ht => (hf n t ht).to_frobenius) Θ Ω K A X₀
      (fun k ω => nativeModeGaussianField C (ν k) (G k ω)) ρ hactual hmatch
  exact ⟨hactual,hcoeff,nativeHistoryCoefficientError_probability_limit μ _ x hcoeff⟩

end AmpLean
