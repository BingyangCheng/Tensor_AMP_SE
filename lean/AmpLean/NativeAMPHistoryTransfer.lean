import AmpLean.NativeOracleRowTransfer
import AmpLean.NativeTrajectoryTransfer
import AmpLean.NativeTrajectoryProjection

/-! The empirical trajectory inherits the oracle W₂ row law. The joint
history law supplies the oracle state marginals and coefficient residual
limits. `NativePopulationMomentMatch` establishes the deterministic moment
identities used in this transfer. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 2600000
universe u

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField nativeAMPPath nativeOraclePath
  nativeTrajectoryStateProjection nativeTrajectoryStateLaw

theorem nativeAMP_trajectory_wasserstein_of_oracle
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
    ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω)
        (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
          (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
          (nativeModeGaussianField C (ν k) (G k ω))) n T)) (ρ n)) 0 := by
  have hstate : ∀ t < T, ∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω)
          (nativeModeGaussianField C (ν k) (G k ω)) t) n i)
      (nativeTrajectoryStateLaw (ρ n) t).measure := by
    intro t ht n
    exact nativeState_row_limit_of_trajectory μ A
      (fun k ω => nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω)
        (nativeModeGaussianField C (ν k) (G k ω)))
      (fun k ω => nativeOraclePath_history_consistent f Θ Ω K (A k ω) (X₀ k ω)
        (nativeModeGaussianField C (ν k) (G k ω))) n T t ht.le (ρ n)
      (empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit μ _ (ρ n) (hrow n))
  have hres := nativeOracleCoefficientResidual_of_row_law μ C
    (fun k => nativeFiniteScale (I := I k) (ν k)) α₀ hlim f T
    (fun n t ht => (hf n t ht).to_frobenius) Θ Ω K A X₀
    (fun k ω => nativeModeGaussianField C (ν k) (G k ω))
    (fun t n => (nativeTrajectoryStateLaw (ρ n) t).measure) hstate hmatch
  have hpath := nativeAMPPath_oracle_transfer_of_wasserstein μ C ν hν a Z ha hZ hα
    f T hf Θ Ω K A X₀ G hG hlaw hscale hdim η hinit hres
  exact nativeTrajectory_wasserstein_transfer μ A _ _ T hpath ρ hrow

end AmpLean
