import AmpLean.NativeOriginalPopulation
import AmpLean.NativeAMPInteractionTransfer

/-! Oracle-to-empirical transfer with the original-law native SE target.
`NativeOriginalPopulation` constructs the population moments. This transfer
takes the scaled oracle row law as input. `NativeOriginalOracleWasserstein`
derives that law from the planted and initial rows and the Gaussian noise. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3600000
universe u

attribute [local irreducible] nativeAMPPath nativeOraclePath nativeModeGaussianField
  nativeScaledOperator nativeAMPHistoryCoefficients nativePopulationHistoryCoefficients
  nativeTrajectoryStateLaw nativeHistoryCoefficientError nativeFiniteScale
  nativeOriginalPopulationStage nativeOriginalPopulationTrajectoryLaw nativeOriginalPopulationReaction

theorem nativeFiniteScale_limit_nonneg {S : Type*} {I : ℕ → S → Type u}
    [Fintype S] [DecidableEq S] [∀ k n, Fintype (I k n)]
    (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k) (α₀ : S → ℝ)
    (hlim : ∀ n, Tendsto (fun k => nativeFiniteScale (I := I k) (ν k) n) atTop (𝓝 (α₀ n))) :
    ∀ n, 0 ≤ α₀ n := by
  intro n
  exact ge_of_tendsto (hlim n)
    (Filter.Eventually.of_forall (fun k => nativeFiniteScale_nonneg (I := I k) (ν k) (hν k) n))

theorem nativeAMP_joint_history_and_coefficients_of_constructed_scaled_oracle
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type u} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1))
    (α₀ : S → ℝ) (hlim : ∀ n, Tendsto
      (fun k => nativeFiniteScale (I := I k) (ν k) n) atTop (𝓝 (α₀ n)))
    (a Z : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hα : ∀ k n, |nativeFiniteScale (I := I k) (ν k) n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeSpectralRowMapRegular (f n t))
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
    (hrow :
      let hα₀ := nativeFiniteScale_limit_nonneg ν hν α₀ hlim;
      let hr := fun n t ht => (hf n t ht).to_frobenius;
      let w := nativeOriginalPopulationStage C α₀ hα₀ η f T hr;
      let Ω := nativeOriginalPopulationReaction C α₀ hα₀ η f T hr;
      let ρ := nativeOriginalPopulationTrajectoryLaw C α₀ hα₀ η f T hr;
      ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
        (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω)
          (nativeOraclePath f w.mean Ω w.covarianceInput (A k ω) (X₀ k ω)
            (nativeScaledOperator (c k) (nativeModeGaussianField C (ν k) (G k ω)))) n T)) (ρ n)) 0) :
    let hr := fun n t ht => (hf n t ht).to_frobenius;
    let hα₀ := nativeFiniteScale_limit_nonneg ν hν α₀ hlim;
    let w := nativeOriginalPopulationStage C α₀ hα₀ η f T hr;
    let Ω := nativeOriginalPopulationReaction C α₀ hα₀ η f T hr;
    let ρ := nativeOriginalPopulationTrajectoryLaw C α₀ hα₀ η f T hr;
    let z := fun k ω => nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
      (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
      (nativeModeGaussianField C (ν k) (G k ω));
    let x := nativePopulationHistoryCoefficients f w.covarianceInput Ω T ρ;
    (∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω) (z k ω) n T)) (ρ n)) 0) ∧
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (nativeFiniteScale (I := I k) (ν k)) f (A k ω) T (z k ω)) x ∧
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (nativeFiniteScale (I := I k) (ν k)) f
        (A k ω) T (z k ω)) x) 0 := by
  dsimp only
  exact nativeAMP_joint_history_and_coefficients_of_scaled_oracle μ C ν hν c hc α₀ hlim a Z ha hZ hα
    f T hf _ _ _ A X₀ G hG hlaw hscale hdim η hinit _ hrow
      (nativeOriginalPopulation_moment_match C α₀ (nativeFiniteScale_limit_nonneg ν hν α₀ hlim)
        η f T (fun n t ht => (hf n t ht).to_frobenius))

end AmpLean
