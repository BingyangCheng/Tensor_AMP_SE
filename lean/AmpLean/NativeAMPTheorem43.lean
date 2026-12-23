import AmpLean.NativeAMPMainTheorem
import AmpLean.NativeAMPCoefficientMeasurability

/-! The manuscript horizon T retains X^0,...,X^(T+1) and B^0,...,B^T.
The original-assumption theorem includes the measurability of its actual
finite-system rows, PL(2) statistics, W2 statistic and coefficient errors. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace AmpLean
set_option maxHeartbeats 4600000

theorem nativeAMP_theorem_4_3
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
    (T : ℕ) (hf : ∀ n t, t < T+1 → NativeSpectralRowMapRegular (f n t))
    (e : (k : ℕ) → Sample k → NativeArrays (I k) P × NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : Fin p) → I k n) → ℝ)
    (he : ∀ k, Measurable (e k)) (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : Fin p) → I k n))
    (hind : ∀ k, IndepFun (e k) (G k) (μ k))
    (η : (n : Fin p) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (fun i => nativeRow (nativeJoinedInitialization ((e k ω).1 n) ((e k ω).2 n)) i)
      (η n)) 0) :
    let H := T+1;
    let hr := fun n t ht => (hf n t ht).to_frobenius;
    let α₀ := fun n => 1/(ν*c n);
    let hα₀ := fun n => (div_pos zero_lt_one (mul_pos hν (hpos n))).le;
    let w := nativeOriginalPopulationStage C α₀ hα₀ η f H hr;
    let Ω := nativeOriginalPopulationReaction C α₀ hα₀ η f H hr;
    let ρ := nativeOriginalPopulationTrajectoryLaw C α₀ hα₀ η f H hr;
    let νI := fun k => nativeCardinalityNoiseScale (I k) ν;
    let α := fun k => nativeFiniteScale (I := I k) (νI k);
    let hα := fun k => nativeFiniteScale_nonneg (νI k)
      (nativeCardinalityNoiseScale_nonneg (I k) ν hν.le);
    let z := fun k ω => nativeAMPPath C (α k) (hα k)
      f (e k ω).1 (e k ω).2 (nativeModeGaussianField C (νI k) (G k ω));
    let x := nativePopulationHistoryCoefficients f w.covarianceInput Ω H ρ;
    (∀ n, PseudoLipschitzTwoRowLimit μ
      (fun k ω => nativeTrajectoryRow (e k ω).1 (z k ω) n H) (ρ n).measure) ∧
    (∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (e k ω).1 (z k ω) n H) (ρ n)) 0) ∧
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (α k) f (e k ω).1 H (z k ω)) x ∧
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (α k) f (e k ω).1 H (z k ω)) x) 0 ∧
    (∀ k n i, Measurable (fun ω => nativeTrajectoryRow (e k ω).1 (z k ω) n H i)) ∧
    (∀ k n, Measurable (fun ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (e k ω).1 (z k ω) n H) (ρ n))) ∧
    (∀ k, Measurable (fun ω => nativeAMPHistoryCoefficients C (α k) f (e k ω).1 H (z k ω))) ∧
    (∀ k, Measurable (fun ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (α k) f (e k ω).1 H (z k ω)) x)) ∧
    (∀ k n (ψ : EuclideanSpace ℝ (NativeTrajectoryIndex (P n) H) → ℝ)
      (A : ℝ≥0), PseudoLipschitzTwoWith A ψ →
      Measurable (fun ω => finiteRowAverage (fun i => ψ
        (nativeTrajectoryRow (e k ω).1 (z k ω) n H i)))) := by
  have hs := nativeAMP_fixed_horizon_state_evolution μ C ν hν hp hR c hpos hc
    f (T+1) hf e G he hG hlaw hind η hinit
  dsimp only at hs ⊢
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_,?_,?_,?_,?_⟩
  · intro k n i
    exact measurable_nativeAMPPathTrajectoryRow C _ _ f (T+1)
      (fun n t ht => (hf n t ht).to_frobenius)
      (fun ω => (e k ω).1) (fun ω => (e k ω).2) (G k) _
      (measurable_fst.comp (he k)) (measurable_snd.comp (he k)) (hG k) n i
  · intro k n
    exact measurable_nativeAMPPathWasserstein C _ _ f (T+1)
      (fun n t ht => (hf n t ht).to_frobenius)
      (fun ω => (e k ω).1) (fun ω => (e k ω).2) (G k) _
      (measurable_fst.comp (he k)) (measurable_snd.comp (he k)) (hG k) n _
  · intro k
    exact measurable_nativeAMPPathHistoryCoefficients C _ _ f (T+1)
      (fun n t ht => (hf n t ht).to_frobenius)
      (fun ω => (e k ω).1) (fun ω => (e k ω).2) (G k) _
      (measurable_fst.comp (he k)) (measurable_snd.comp (he k)) (hG k)
  · intro k
    exact measurable_nativeAMPPathHistoryCoefficientError C _ _ f (T+1)
      (fun n t ht => (hf n t ht).to_frobenius)
      (fun ω => (e k ω).1) (fun ω => (e k ω).2) (G k) _
      (measurable_fst.comp (he k)) (measurable_snd.comp (he k)) (hG k) _
  · intro k n ψ A hψ
    exact measurable_nativeAMPPathPL2Average C _ _ f (T+1)
      (fun n t ht => (hf n t ht).to_frobenius)
      (fun ω => (e k ω).1) (fun ω => (e k ω).2) (G k) _
      (measurable_fst.comp (he k)) (measurable_snd.comp (he k)) (hG k) n ψ hψ.continuous.measurable

end AmpLean
