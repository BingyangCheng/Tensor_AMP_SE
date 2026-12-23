import AmpLean.NativeAMPOriginalRegime
import AmpLean.EmpiricalWassersteinEventualTests

/-! Fixed-horizon state evolution for the actual general-core AMP from
the original model assumptions. Channel serialization and all source
normalizations are constructed inside the proof. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 4600000

theorem nativeAMP_fixed_horizon_state_evolution
    {p : ℕ} {Sample : ℕ → Type} {I : ℕ → Fin p → Type} {P : Fin p → Type}
    [∀ k, MeasurableSpace (Sample k)]
    [∀ k n, Fintype (I k n)] [∀ k n, DecidableEq (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)] [∀ n, Nonempty (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : Fin p) → P n) → ℝ) (ν : ℝ) (hν : 0 < ν) (hp : 3 ≤ p)
    (hR : Tendsto (fun k => nativeCardinalityReference (I k)) atTop atTop)
    (c : Fin p → ℝ) (hpos : ∀ n, 0 < c n)
    (hc : ∀ n, Tendsto (fun k =>
      (Fintype.card (I k n) : ℝ)/nativeCardinalityReference (I k)) atTop (𝓝 (c n)))
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (H : ℕ) (hf : ∀ n t, t < H → NativeSpectralRowMapRegular (f n t))
    (e : (k : ℕ) → Sample k → NativeArrays (I k) P × NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : Fin p) → I k n) → ℝ)
    (he : ∀ k, Measurable (e k)) (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : Fin p) → I k n))
    (hind : ∀ k, IndepFun (e k) (G k) (μ k))
    (η : (n : Fin p) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (fun i => nativeRow (nativeJoinedInitialization ((e k ω).1 n) ((e k ω).2 n)) i)
      (η n)) 0) :
    let hr := fun n t ht => (hf n t ht).to_frobenius;
    let α₀ := fun n => 1/(ν*c n);
    let hα₀ := fun n => (div_pos zero_lt_one (mul_pos hν (hpos n))).le;
    let w := nativeOriginalPopulationStage C α₀ hα₀ η f H hr;
    let Ω := nativeOriginalPopulationReaction C α₀ hα₀ η f H hr;
    let ρ := nativeOriginalPopulationTrajectoryLaw C α₀ hα₀ η f H hr;
    let νI := fun k => nativeCardinalityNoiseScale (I k) ν;
    let z := fun k ω => nativeAMPPath C (nativeFiniteScale (I := I k) (νI k))
      (nativeFiniteScale_nonneg (νI k) (nativeCardinalityNoiseScale_nonneg (I k) ν hν.le))
      f (e k ω).1 (e k ω).2 (nativeModeGaussianField C (νI k) (G k ω));
    let x := nativePopulationHistoryCoefficients f w.covarianceInput Ω H ρ;
    (∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω => nativeTrajectoryRow (e k ω).1 (z k ω) n H) (ρ n).measure) ∧
    (∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (e k ω).1 (z k ω) n H) (ρ n)) 0) ∧
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (nativeFiniteScale (I := I k) (νI k)) f (e k ω).1 H (z k ω)) x ∧
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (nativeFiniteScale (I := I k) (νI k)) f
        (e k ω).1 H (z k ω)) x) 0 := by
  classical
  let L := Fintype.card ((n : Fin p) → P n)
  let ord : ((n : Fin p) → P n) ≃ Fin L := Fintype.equivFin _
  have hL : 0 < L := Fintype.card_pos
  have hs := nativeAMP_joint_history_and_coefficients_of_cardinality_regime ord hL μ C ν hν hp
    hR c hpos hc f H hf e G he hG hlaw hind η hinit
  dsimp only at hs ⊢
  refine ⟨?_, hs⟩
  intro n
  apply eventual_empiricalWassersteinTwo_pseudoLipschitzTwoRowLimit μ _ _ _ (hs.1 n)
  have hn := nativeCardinalityRegime_eventually_nonempty (by omega : 0 < p) hR c hpos hc
  exact hn.mono (fun _ hk => hk n)

end AmpLean
