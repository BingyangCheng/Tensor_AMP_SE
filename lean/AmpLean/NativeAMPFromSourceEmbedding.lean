import AmpLean.NativeOriginalOracleWasserstein
import AmpLean.NativeAMPConstructedPopulationTransfer

/-! The source embedding provides the oracle row law for empirical-coefficient AMP.
This theorem takes the size, proportion and scale bounds as hypotheses.
`NativeAMPOriginalRegime` derives them from the geometric growth assumptions. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 4600000

theorem nativeAMP_joint_history_and_coefficients_of_source_embedding
    {p : ℕ} {Sample : ℕ → Type} {I : ℕ → Fin p → Type} {P : Fin p → Type}
    [∀ k, MeasurableSpace (Sample k)]
    [∀ k n, Fintype (I k n)] [∀ k n, DecidableEq (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    {L : ℕ} (ord : ((n : Fin p) → P n) ≃ Fin L) (hL : 0 < L)
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : Fin p) → P n) → ℝ) (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k)
    (g : ℝ) (lam : Fin p → ℝ) (hpos : ∀ n, 0 < lam n)
    (hp : 3 ≤ p) (hg : 0 ≤ g)
    (hratio : Tendsto
      (fun k => g/nativeSourceInteractionScale p (Fintype.card ((n : Fin p) × I k n)) (ν k)) atTop (𝓝 1))
    (α₀ : Fin p → ℝ)
    (hlim : ∀ n, Tendsto (fun k => nativeFiniteScale (I := I k) (ν k) n) atTop (𝓝 (α₀ n)))
    (hscale : α₀ = nativeSparseReactionScale g lam)
    (a Z : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hα : ∀ k n, |nativeFiniteScale (I := I k) (ν k) n| ≤ a)
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (H : ℕ) (hf : ∀ n t, t < H → NativeSpectralRowMapRegular (f n t))
    (e : (k : ℕ) → Sample k → NativeArrays (I k) P × NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : Fin p) → I k n) → ℝ)
    (he : ∀ k, Measurable (e k)) (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : Fin p) → I k n))
    (hind : ∀ k, IndepFun (e k) (G k) (μ k))
    (hfield : ∀ k n, nativeGaussianFieldThreshold (I₀ := I k n)
      (I := fun m : {m : Fin p // m ≠ n} => I k m) (nativeModeCore C n) (ν k) ≤ Z)
    (hdim : ∀ n, Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop)
    (hprop : ∀ n, Tendsto
      (fun k => sourceSpeciesProportion (Sigma.fst : ((m : Fin p) × I k m) → Fin p) n) atTop (𝓝 (lam n)))
    (η : (n : Fin p) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow
        (nativeJoinedInitialization ((e k ω).1 n) ((e k ω).2 n)) i)) (η n)) 0) :
    let hr := fun n t ht => (hf n t ht).to_frobenius;
    let hα₀ := nativeFiniteScale_limit_nonneg ν (fun k => (hν k).le) α₀ hlim;
    let w := nativeOriginalPopulationStage C α₀ hα₀ η f H hr;
    let Ω := nativeOriginalPopulationReaction C α₀ hα₀ η f H hr;
    let ρ := nativeOriginalPopulationTrajectoryLaw C α₀ hα₀ η f H hr;
    let z := fun k ω => nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
      (nativeFiniteScale_nonneg (ν k) (hν k).le) f (e k ω).1 (e k ω).2
      (nativeModeGaussianField C (ν k) (G k ω));
    let x := nativePopulationHistoryCoefficients f w.covarianceInput Ω H ρ;
    (∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (e k ω).1 (z k ω) n H)) (ρ n)) 0) ∧
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (nativeFiniteScale (I := I k) (ν k)) f (e k ω).1 H (z k ω)) x ∧
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (nativeFiniteScale (I := I k) (ν k)) f
        (e k ω).1 H (z k ω)) x) 0 := by
  have hamb : Tendsto (fun k => (Fintype.card ((n : Fin p) × I k n) : ℝ)) atTop atTop := by
    let n : Fin p := ⟨0,by omega⟩
    have hbound (k : ℕ) : (Fintype.card (I k n) : ℝ) ≤
        (Fintype.card ((m : Fin p) × I k m) : ℝ) := by
      rw [Fintype.card_sigma,Nat.cast_sum]
      exact Finset.single_le_sum
        (f := fun m : Fin p => (Fintype.card (I k m) : ℝ))
        (fun m _ => Nat.cast_nonneg _) (Finset.mem_univ n)
    exact tendsto_atTop_mono hbound (hdim n)
  dsimp only
  apply nativeAMP_joint_history_and_coefficients_of_constructed_scaled_oracle μ C ν
    (fun k => (hν k).le)
    (fun k => g/nativeSourceInteractionScale p (Fintype.card ((n : Fin p) × I k n)) (ν k))
    hratio α₀ hlim a Z ha hZ hα f H hf
    (fun k ω => (e k ω).1) (fun k ω => (e k ω).2) G hG hlaw hfield hdim η hinit
  dsimp only
  intro n
  exact nativeOriginalScaledOracle_wasserstein ord hL C α₀
    (nativeFiniteScale_limit_nonneg ν (fun k => (hν k).le) α₀ hlim) η f H
    (fun n t ht => (hf n t ht).to_frobenius) g lam hpos hscale ν hν μ e G he hG hlaw hind
    hprop hp hg hamb hinit n

end AmpLean
