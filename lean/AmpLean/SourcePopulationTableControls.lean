import AmpLean.SourcePathCouplingLimit

/-! The reaction convergence required by finite-path comparison is supplied
by the actual constructed population recursion. The whole finite table is
controlled at once; the target field covariance may be singular. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2400000

section Population
variable {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ a, (e a)^2) (η s))
    (γ : (Fin p → S) → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ)

noncomputable def sourcePopulationReactionTable (t : ℕ) : GaussianStackIndex Unit t → S → ℝ :=
  sourceGaussianPopulationReaction η (sourcePopulationFactor η γ lam φ t)
    γ lam (φ t) (dφ t) none

noncomputable def sourceRegularizedReactionTable (T : ℕ) (ε δ τ : ℝ) (t : ℕ) :
    GaussianStackIndex Unit t → S → ℝ :=
  sourceGaussianPopulationReaction
    (fun s => gaussianDitherCovariateLaw (J := Fin (T+1)) (η s))
    (sourceDitherPopulationFactor η (sameDegreeFillAmplitudes γ ε τ) lam φ (sourceDitherTime T) δ t)
    (sameDegreeFillAmplitudes γ ε τ) lam (sourceFixedDitherMaps φ T δ t)
    (sourceFixedDitherDerivatives dφ T t) none

variable (T : ℕ)
    (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → GaussianStackIndex Unit t → ℝ≥0)
    (hd : ∀ t < T, ∀ s l r, LipschitzWith (B t s l r) (fun x => dφ t s l x (Pi.single r 1)))
    (ε δ : ℕ → ℝ) (τ : ℝ) (hδ0 : ∀ k, 0 ≤ δ k)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))

include hη hγ hlam hφ hd hδ0 hε hδ

theorem sourceRegularizedReactionTable_tendsto (t : ℕ) (ht : t < T) :
    Tendsto (fun k => sourceRegularizedReactionTable η γ lam φ dφ T (ε k) (δ k) τ t)
      atTop (𝓝 (sourcePopulationReactionTable η γ lam φ dφ t)) := by
  have h := sourceDitherPopulationReaction_tendsto_zero η γ lam φ (sourceDitherTime T) hη A
    (fun k => sameDegreeFillAmplitudes γ (ε k) τ)
    (sameDegreeFillAmplitudes_tendsto γ hγ ε hε τ) δ hδ0 hlam hδ t
    (fun u hu => hφ u (lt_of_le_of_lt hu ht))
    (fun u hu => sourceDitherTime_injective T u (hu.trans ht.le)) (dφ t) (B t) (hd t ht)
  exact (continuous_apply none).continuousAt.tendsto.comp h

theorem sourceRegularizedReactionTable_controls :
    let β := sourcePopulationReactionTable η γ lam φ dφ
    let βseq := fun k => sourceRegularizedReactionTable η γ lam φ dφ T (ε k) (δ k) τ
    Tendsto (fun k => sourceReactionTableNorm (fun t r s => β t r s-βseq k t r s) T)
      atTop (𝓝 0) ∧
    ∃ b ≥ 0, (∀ t < T, ∀ r s, |β t r s| ≤ b) ∧
      ∀ᶠ k in atTop, ∀ t < T, ∀ r s, |βseq k t r s| ≤ b := by
  dsimp only
  have h := sourceRegularizedReactionTable_tendsto η hη γ hγ lam hlam φ dφ T A hφ B hd
    ε δ τ hδ0 hε hδ
  exact ⟨sourceReactionTableNorm_tendsto_zero _ _ T h,
    sourceReactionTable_eventually_uniform _ _ T h⟩

/-- Actual population coefficients in both recursions. Path localization,
coefficient convergence and the error recurrence are all internal conclusions. -/
theorem sourcePopulationPathCoupling_nested
    {Ω : ℕ → Type*} {Θ D : ℕ → Type}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (herow : ∀ n s i, Measurable (fun θ => erow n s θ i))
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (he : ∀ n, Measurable (e n)) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hlampos : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0)
    (hp : 0 < p) (hτ : 0 ≤ τ) (hε0 : ∀ k, 0 ≤ ε k) :
    ∀ q > 0, ∀ ζ > 0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ((μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1))))).real
        {z | q < sourceDitherPathError (erow n) (σ n) φ T
          (sourcePopulationReactionTable η γ lam φ dφ)
          (sourceRegularizedReactionTable η γ lam φ dφ T (ε k) (δ k) τ)
          (fun w => σ n ∘ w) γ (G n z.1) (e n z.1) z.2 (ε k) (δ k) τ} ≤ ζ := by
  exact sourceDitherPathError_wasserstein_nested μ σ erow herow e G he hG hnoise
    η hη lam hlampos hprop hdim hinit hp γ hγ φ T (fun t s => A t s none)
    (fun t ht s => hφ t ht s none) _ _
    (sourceRegularizedReactionTable_tendsto η hη γ hγ lam hlam φ dφ T A hφ B hd
      ε δ τ hδ0 hε hδ) ε δ τ hτ hε0 hδ0 hε hδ

end Population
end AmpLean
