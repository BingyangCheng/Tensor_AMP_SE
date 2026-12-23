import AmpLean.SourceDitherPath

/-! Fixed positive same-degree fill and query dither for the actual source.
The fill gives positive amplitude bounds and the dither gives positive
definite population query Grams. `SourceDegeneratePL2History` uses the PL(2)
limit at fixed regularization to recover the original source law. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2200000

theorem sameDegreeFillAmplitudes_uniform_bounds {J : Type*} [Fintype J]
    (γ : J → ℝ) (ε τ : ℝ) (j : J) :
    Real.sqrt (ε*τ) ≤ sameDegreeFillAmplitudes γ ε τ j ∧
      sameDegreeFillAmplitudes γ ε τ j ≤ ∑ u, sameDegreeFillAmplitudes γ ε τ u := by
  classical
  exact ⟨sameDegreeFillAmplitudes_lower γ ε τ j,
    Finset.single_le_sum (fun u _ => Real.sqrt_nonneg ((γ u)^2+ε*τ)) (Finset.mem_univ j)⟩

theorem source_filled_dither_gaussian_pl2_history
    {Ω : ℕ → Type*} {Θ D : ℕ → Type} {S : Type} {C : S → Type*} {p : ℕ}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [Nonempty S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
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
    (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ)
    (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ)
    (T : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (A B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (hb : ∀ t < T, ∀ s l x, ‖dφ t s l x‖₊ ≤ B t s l)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0) :
    SourceDitherPL2History μ σ erow e G η (sameDegreeFillAmplitudes γ ε τ) lam φ dφ T δ := by
  exact source_dither_gaussian_pl2_history μ σ erow herow e G he hG hnoise hind η hη
    lam hlam hprop φ hφm hprefix dφ hdm hd hp (sameDegreeFillAmplitudes γ ε τ)
    (Real.sqrt (ε*τ)) (∑ u, sameDegreeFillAmplitudes γ ε τ u)
    (Real.sqrt_pos.mpr (mul_pos hε hτ)) (sameDegreeFillAmplitudes_uniform_bounds γ ε τ)
    T δ hδ A B hφ hb hdim hinit

end AmpLean
