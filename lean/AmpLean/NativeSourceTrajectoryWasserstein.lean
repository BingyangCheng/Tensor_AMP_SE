import AmpLean.NativeCanonicalSourcePopulation
import AmpLean.SourceEmpiricalWasserstein

/-! The signed-core readout of the serialized path has the constructed native
trajectory law in W₂. The native row maps supply query and readout regularity.
`NativeCanonicalSourcePath` identifies the finite path with the native oracle,
and `NativeSourceOracleWasserstein` transfers the row law to that oracle. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
namespace AmpLean
set_option maxHeartbeats 3400000

theorem secondMomentLaw_eq_of_measure_eq
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : SecondMomentLaw E) (h : μ.measure = ν.measure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

section Native
variable {p : ℕ} {P : Fin p → Type*}
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ m, 0 ≤ lam m)
    (hscale : α = nativeSparseReactionScale g lam)

include hlam hscale

theorem nativeSourceTrajectorySecondMomentLaw (n : Fin p)
    (K : ℝ≥0)
    (hK : let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
      LipschitzWith K (nativeSourceTrajectoryReadout ord C n H
        (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n))) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    (gaussianHistorySecondMomentLaw (η n)
      (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam φ (H*L) n) (hη n)).mapLipschitz
        (nativeSourceTrajectoryReadout ord C n H
          (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n)) K hK =
      nativePopulationTrajectoryLaw η f z hη hf n := by
  apply secondMomentLaw_eq_of_measure_eq
  exact nativeCanonicalSourcePopulation_trajectory_law ord hL C α hα η f hη H hf
    g lam hlam hscale n

variable {Ω Θ D : ℕ → Type}
    [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (Θ k)]
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (σ : (k : ℕ) → D k → Fin p)
    (erow : (k : ℕ) → (n : Fin p) → Θ k → D k → (P n ⊕ P n) → ℝ)
    (herow : ∀ k n i, Measurable (fun θ => erow k n θ i))
    (e : (k : ℕ) → Ω k → Θ k) (G : (k : ℕ) → Ω k → (Fin p → D k) → ℝ)
    (he : ∀ k, Measurable (e k)) (hG : ∀ k, Measurable (G k))
    (hnoise : ∀ k, (μ k).map (G k) = standardGaussianVector (Fin p → D k))
    (hind : ∀ k, IndepFun (e k) (G k) (μ k))
    (hpos : ∀ n, 0 < lam n)
    (hprop : ∀ n, Tendsto (fun k => sourceSpeciesProportion (σ k) n) atTop (𝓝 (lam n)))
    (hp : 3 ≤ p) (hg : 0 ≤ g)
    (hdim : Tendsto (fun k => (Fintype.card (D k) : ℝ)) atTop atTop)
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (fun i : {i : D k // σ k i = n} =>
        euclideanStaticCoordinates (P n ⊕ P n) (erow k n (e k ω) i))
      (euclideanStaticSecondMomentLaw (η n) (hη n))) 0)

include herow he hG hnoise hind hpos hprop hp hg hdim hinit

omit hlam in
theorem nativeSerializedSourceTrajectory_wasserstein (n : Fin p) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (fun i : {i : D k // σ k i = n} =>
        nativeSourceTrajectoryReadout ord C n H
          (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n)
          (sourcePathRow (erow k) (σ k) φ
            (sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ)
            (fun w => nativeDistinctModeInteraction g (σ k ∘ w))
            (G k ω) (e k ω) (H*L) n i))
      (nativePopulationTrajectoryLaw η f z hη hf n)) 0 := by
  classical
  letI : Nonempty (Fin p) := ⟨⟨0,by omega⟩⟩
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  obtain ⟨A,B,B',hA,hB,hB'⟩ := nativeSourceQueryRegularity ord hL C z.mean z.covarianceInput f H hf
  obtain ⟨K,hK⟩ := nativeSourceTrajectoryReadout_lipschitz ord C n H
    (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n) (hf n)
  have h := source_degenerate_empirical_wasserstein_readout μ σ erow herow e G he hG hnoise
    hind η hη lam hpos hprop
    (nativeSourceQueries ord hL C z.mean z.covarianceInput f H)
    (nativeSourceQueries_measurable ord hL C z.mean z.covarianceInput f H hf)
    (nativeSourceQueries_prefix ord hL C z.mean z.covarianceInput f H)
    (nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H)
    (nativeSourceQueryDerivatives_measurable ord hL C z.mean z.covarianceInput f H hf)
    (nativeSourceQueries_hasFDerivAt ord hL C z.mean z.covarianceInput f H hf)
    hp (nativeDistinctModeInteraction g) (nativeDistinctModeInteraction_nonneg g hg)
    (H*L) A B (fun u _ s l => hA u s l) (fun u _ s l x => hB u s l x)
    B' (fun u _ s l r => hB' u s l r) hdim hinit n
    (nativeSourceTrajectoryReadout ord C n H
      (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n)) K hK
  rw [nativeSourceTrajectorySecondMomentLaw ord hL C α hα η f hη H hf
    g lam (fun m => (hpos m).le) hscale n K hK] at h
  exact h

end Native
end AmpLean
