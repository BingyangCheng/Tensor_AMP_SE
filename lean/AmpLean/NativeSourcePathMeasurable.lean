import AmpLean.NativeSourceOracleWasserstein
import AmpLean.SourceWassersteinMeasurability

/-! Actual decoded source rows and their native oracle identification are
measurable functions of the complete static array and tensor sample. This
is independent of any state-evolution limit. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3600000

section Readout
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ)
    (Θ : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : Fin p) → NativeCovariance (P n))
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (H : ℕ) (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ : (Fin p → ((m : Fin p) × I m)) → ℝ)
    {Sample : Type} [MeasurableSpace Sample]
    (e : Sample → NativeArrays I P × NativeArrays I P)
    (G : Sample → (Fin p → ((m : Fin p) × I m)) → ℝ)
    (he : Measurable e) (hG : Measurable G)

include hf he hG

theorem measurable_nativeSourcePathRow (n : Fin p) (i : I n) :
    Measurable (fun ω => nativeSourcePathRow ord hL C Θ K f H β γ
      (G ω) (e ω).1 (e ω).2 n i) := by
  exact measurable_sourcePathRow nativeSourceStaticRows measurable_nativeSourceStaticRows Sigma.fst
    (nativeSourceQueries ord hL C Θ K f H)
    (nativeSourceQueries_measurable ord hL C Θ K f H hf) β γ e G he hG (H*L) n ⟨n,i⟩

theorem measurable_nativeSourcePathTrajectoryRow (n : Fin p) (i : I n) :
    Measurable (fun ω => nativeSourceTrajectoryReadout ord C n H
      (fun t => Θ t n) (fun t => K t n) (f n)
      (nativeSourcePathRow ord hL C Θ K f H β γ (G ω) (e ω).1 (e ω).2 n i)) := by
  obtain ⟨A,hA⟩ := nativeSourceTrajectoryReadout_lipschitz ord C n H
    (fun t => Θ t n) (fun t => K t n) (f n) (hf n)
  exact hA.continuous.measurable.comp
    (measurable_nativeSourcePathRow ord hL C Θ K f H hf β γ e G he hG n i)

end Readout

section Canonical
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Nonempty (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ m, 0 ≤ lam m)
    (hscale : α = nativeSparseReactionScale g lam)
    (ν : ℝ) (hν : 0 < ν)
    {Sample : Type} [MeasurableSpace Sample]
    (e : Sample → NativeArrays I P × NativeArrays I P)
    (G : Sample → (Fin p → ((m : Fin p) × I m)) → ℝ)
    (he : Measurable e) (hG : Measurable G)

include ord hL hlam hscale hν he hG

theorem measurable_nativeCanonicalScaledOracleRow (n : Fin p) (i : I n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    Measurable (fun ω => nativeTrajectoryRow (e ω).1
      (nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput
        (e ω).1 (e ω).2
        (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
          (nativeModeGaussianField C ν (nativeOrbitGaussian I (G ω))))) n H i) := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam
    (nativeSourceQueries ord hL C z.mean z.covarianceInput f H)
    (nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H)
  have h := measurable_nativeSourcePathTrajectoryRow ord hL C z.mean z.covarianceInput f H hf β
    (fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)) e G he hG n i
  have hr (ω : Sample) := nativeCanonicalSourceTrajectoryRow ord hL C α hα η f hη H hf
    g lam hlam hscale ν hν (G ω) (e ω).1 (e ω).2 n i
  dsimp only at hr
  dsimp only [z,β] at h
  simpa only [hr] using h

omit hG in
theorem measurable_nativeCanonicalOriginalOracleRow
    (Gr : Sample → ((m : Fin p) → I m) → ℝ) (hGr : Measurable Gr)
    (n : Fin p) (i : I n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    Measurable (fun ω => nativeTrajectoryRow (e ω).1
      (nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput
        (e ω).1 (e ω).2
        (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
          (nativeModeGaussianField C ν (Gr ω)))) n H i) := by
  let Ge := fun ω => nativeEmbeddedNoise I Gr (ω,0)
  have hGe : Measurable Ge :=
    (measurable_gaussianExtendedNoise (nativePermutationProjection I) Gr hGr).comp
      (measurable_id.prodMk measurable_const)
  have h := measurable_nativeCanonicalScaledOracleRow ord hL C α hα η f hη H hf
    g lam hlam hscale ν hν e Ge he hGe n i
  dsimp only at h ⊢
  simpa only [Ge,nativeEmbeddedNoise_recover] using h

omit hG in
theorem measurable_nativeCanonicalOriginalOracleWasserstein
    (Gr : Sample → ((m : Fin p) → I m) → ℝ) (hGr : Measurable Gr) (n : Fin p)
    (ρ : SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) H))) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    Measurable (fun ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (e ω).1
        (nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput
          (e ω).1 (e ω).2
          (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
            (nativeModeGaussianField C ν (Gr ω)))) n H) ρ) := by
  dsimp only
  apply measurable_empiricalWassersteinTwo_rows
  intro i
  exact measurable_nativeCanonicalOriginalOracleRow ord hL C α hα η f hη H hf
    g lam hlam hscale ν hν e he Gr hGr n i

end Canonical
end AmpLean
