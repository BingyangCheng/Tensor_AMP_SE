import AmpLean.SourceDegeneratePL2History
import AmpLean.ProbabilityFinitePrefix
import AmpLean.SourceQueryReadouts

/-! Positive limiting species proportions suffice for the sparse source
PL(2) theorem. Empty species in a finite prefix are harmless; the auxiliary
W2 statistic is used only to state initialization on all dimensions.
The final theorem also allows general fixed Lipschitz readouts. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 3000000

section Source
variable {Ω Θ D : ℕ → Type} {S : Type} {C : S → Type*} {p : ℕ}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [Nonempty S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S)
    (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (herow : ∀ n s i, Measurable (fun θ => erow n s θ i))
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (he : ∀ n, Measurable (e n)) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hind : ∀ n, IndepFun (e n) (G n) (μ n))
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun x : C s → ℝ => ∑ c, (x c)^2) (η s))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (hφm : ∀ t s l, Measurable (φ t s l))
    (hprefix : ∀ t s l x,
      φ (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x))
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ)
    (hdm : ∀ t s l, Measurable (dφ t s l))
    (hd : ∀ t s l x w, HasFDerivAt
      (fun v => φ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (x,v)))
      (dφ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (x,w))) w)
    (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (T : ℕ) (A B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (hb : ∀ t < T, ∀ s l x, ‖dφ t s l x‖₊ ≤ B t s l)
    (B' : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → ℝ≥0)
    (hdlip : ∀ t < T, ∀ s l r, LipschitzWith (B' t s l r) (fun x => dφ t s l x (Pi.single r 1)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => empiricalWassersteinTwo
      (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0)

include herow he hG hnoise hind hη hlam hprop hφm hprefix hdm hd hp hγ hφ hb hdlip hdim hinit

theorem source_degenerate_eventual_path_pl2_history (s : S) :
    PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourcePathRow (erow n) (σ n) φ (sourcePopulationReactionTable η γ lam φ dφ)
          (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T s i)
      (euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ T s)) := by
  obtain ⟨N,hN⟩ := sourceSpecies_eventually_nonempty σ lam hlam hprop
  letI : ∀ n s, Nonempty {i : D (n+N) // σ (n+N) i = s} :=
    fun n s => hN (n+N) (by omega) s
  have hshift : Tendsto (fun n : ℕ => n+N) atTop atTop := tendsto_add_atTop_nat N
  have hi (s : S) : ProbabilityLimit (fun n => μ (n+N))
      (fun n ω => wassersteinTwo
        (empiricalSecondMomentLaw (fun i : {i : D (n+N) // σ (n+N) i = s} =>
          euclideanStaticCoordinates (C s) (erow (n+N) s (e (n+N) ω) i)))
        (euclideanStaticSecondMomentLaw (η s) (hη s))) 0 := by
    have hs := (probabilityLimit_shift_iff μ
      (fun n ω => empiricalWassersteinTwo
        (fun i : {i : D n // σ n i = s} =>
          euclideanStaticCoordinates (C s) (erow n s (e n ω) i))
        (euclideanStaticSecondMomentLaw (η s) (hη s))) 0 N).mpr (hinit s)
    simpa only [empiricalWassersteinTwo_nonempty] using hs
  have hs := source_degenerate_path_pl2_history
    (fun n => μ (n+N)) (fun n => σ (n+N)) (fun n => erow (n+N))
    (fun n => herow (n+N)) (fun n => e (n+N)) (fun n => G (n+N))
    (fun n => he (n+N)) (fun n => hG (n+N)) (fun n => hnoise (n+N))
    (fun n => hind (n+N)) η hη lam hlam (fun s => (hprop s).comp hshift)
    φ hφm hprefix dφ hdm hd hp γ hγ T A B hφ hb B' hdlip (hdim.comp hshift) hi s
  exact (pseudoLipschitzTwoRowLimit_shift_iff μ
    (fun n ω (i : {i : D n // σ n i = s}) =>
      sourcePathRow (erow n) (σ n) φ (sourcePopulationReactionTable η γ lam φ dφ)
        (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T s i)
    (euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ T s)) N).mp hs

theorem source_degenerate_eventual_path_pl2_readout
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (s : S) (g : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T) → E)
    (K : ℝ≥0) (hg : LipschitzWith K g) :
    PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        g (sourcePathRow (erow n) (σ n) φ (sourcePopulationReactionTable η γ lam φ dφ)
          (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T s i))
      ((gaussianHistorySecondMomentLaw (η s)
        (sourcePopulationFactor η γ lam φ T s) (hη s)).mapLipschitz g K hg).measure := by
  exact pseudoLipschitzTwoRowLimit_lipschitz μ _ _
    (source_degenerate_eventual_path_pl2_history μ σ erow herow e G he hG hnoise hind η hη
      lam hlam hprop φ hφm hprefix dφ hdm hd hp γ hγ T A B hφ hb B' hdlip hdim hinit s)
    g K hg

theorem source_degenerate_eventual_joint_query_history (s : S) :
    let β := sourcePopulationReactionTable η γ lam φ dφ
    PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        (sourcePathRow (erow n) (σ n) φ β (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T s i,
          sourceHistoryQueries (sourceRowQueries (erow n) (σ n) φ) T
            (sourceCorrectedPath (sourceRowQueries (erow n) (σ n) φ) (σ n) β
              (fun w => γ (σ n ∘ w)) (G n ω) (e n ω) T) i))
      ((euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ T s)).map
        (sourceJointQueryReadout φ T s)) := by
  obtain ⟨K,hK⟩ := sourceJointQueryReadout_lipschitz φ hprefix T A hφ s
  have h := source_degenerate_eventual_path_pl2_readout μ σ erow herow e G he hG hnoise
    hind η hη lam hlam hprop φ hφm hprefix dφ hdm hd hp γ hγ T A B hφ hb B' hdlip
    hdim hinit s (sourceJointQueryReadout φ T s) K hK
  dsimp only
  simpa only [sourcePathRow_joint_queries_eq φ _ _ hprefix] using h

end Source
end AmpLean
