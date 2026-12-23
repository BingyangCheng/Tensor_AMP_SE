import AmpLean.NativeAMPFromSourceEmbedding
import AmpLean.NativeCardinalityBounds

/-! The actual finite-system AMP under the literal geometric-reference
growth regime. All source scales, proportions and common bounds are
derived, and the finite prefix is retained in the final AMP path. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 4600000

theorem nativeAMP_joint_history_and_coefficients_of_cardinality_regime
    {p : ℕ} {Sample : ℕ → Type} {I : ℕ → Fin p → Type} {P : Fin p → Type}
    [∀ k, MeasurableSpace (Sample k)]
    [∀ k n, Fintype (I k n)] [∀ k n, DecidableEq (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    {L : ℕ} (ord : ((n : Fin p) → P n) ≃ Fin L) (hL : 0 < L)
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
    (∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (e k ω).1 (z k ω) n H) (ρ n)) 0) ∧
    ProbabilityLimit μ (fun k ω => nativeAMPHistoryCoefficients C
      (nativeFiniteScale (I := I k) (νI k)) f (e k ω).1 H (z k ω)) x ∧
    ProbabilityLimit μ (fun k ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C (nativeFiniteScale (I := I k) (νI k)) f
        (e k ω).1 H (z k ω)) x) 0 := by
  have hp0 : 0 < p := by omega
  obtain ⟨N,a,Z,ha,hZ,hN⟩ := nativeCardinalityRegime_common_prefix hp0 hR c hpos hc C ν hν
  letI : ∀ k n, Nonempty (I (k+N) n) := fun k n => (hN (k+N) (by omega)).1 n
  have hshift : Tendsto (fun k : ℕ => k+N) atTop atTop := tendsto_add_atTop_nat N
  let g := nativeSourceInteractionScale p (∑ m, c m) ν
  let lam := fun n => c n/(∑ m, c m)
  have hsum : 0 < ∑ m, c m := Finset.sum_pos'
    (fun m _ => (hpos m).le) ⟨⟨0,hp0⟩,Finset.mem_univ _,hpos ⟨0,hp0⟩⟩
  have hlam : ∀ n, 0 < lam n := fun n => div_pos (hpos n) hsum
  have hνI : ∀ k, 0 < nativeCardinalityNoiseScale (I (k+N)) ν :=
    fun k => (hN (k+N) (by omega)).2.1
  have hi : ∀ n, ProbabilityLimit (fun k => μ (k+N)) (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : I (k+N) n => nativeRow
        (nativeJoinedInitialization ((e (k+N) ω).1 n) ((e (k+N) ω).2 n)) i)) (η n)) 0 := by
    intro n
    have hs := (probabilityLimit_shift_iff μ
      (fun k ω => empiricalWassersteinTwo
        (fun i => nativeRow (nativeJoinedInitialization ((e k ω).1 n) ((e k ω).2 n)) i)
        (η n)) 0 N).mpr (hinit n)
    simpa only [empiricalWassersteinTwo_nonempty] using hs
  have hs := nativeAMP_joint_history_and_coefficients_of_source_embedding ord hL
    (fun k => μ (k+N)) C (fun k => nativeCardinalityNoiseScale (I (k+N)) ν) hνI
    g lam hlam hp (nativeSourceInteractionScale_nonneg _ _ _)
    ((nativeCardinalityRegime_fixedScaleRatio_limit hp0 hR c hpos hc ν hν).comp hshift)
    (fun n => 1/(ν*c n))
    (fun n => (nativeCardinalityRegime_finiteScale_limit hp0 hR c hpos hc ν hν n).comp hshift)
    (nativeCardinalityRegime_reactionScale hp0 hR c hpos hc ν hν)
    a Z ha hZ (fun k n => (hN (k+N) (by omega)).2.2.1 n) f H hf
    (fun k => e (k+N)) (fun k => G (k+N)) (fun k => he (k+N)) (fun k => hG (k+N))
    (fun k => hlaw (k+N)) (fun k => hind (k+N))
    (fun k n => (hN (k+N) (by omega)).2.2.2 n)
    (fun n => (nativeCardinalityRegime_mode_growth hp0 hR c hpos hc n).comp hshift)
    (fun n => (nativeCardinalityRegime_species_limit hp0 hR c hpos hc n).comp hshift) η hi
  dsimp only at hs ⊢
  refine ⟨?_,?_,?_⟩
  · intro n
    apply (probabilityLimit_shift_iff μ _ 0 N).mp
    simpa only [empiricalWassersteinTwo_nonempty] using hs.1 n
  · exact (probabilityLimit_shift_iff μ _ _ N).mp hs.2.1
  · exact (probabilityLimit_shift_iff μ _ 0 N).mp hs.2.2

end AmpLean
