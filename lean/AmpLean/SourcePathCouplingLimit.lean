import AmpLean.SourcePathCouplingTail

/-! Nested probability convergence of the actual finite source paths, from
the original specieswise W2 initialization. Ambient dimension tends to
infinity with the regularization fixed; no dimension-dependent parameter
choice is used. Reaction-table convergence is connected separately to the
constructed population recursion. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2400000

noncomputable def sourceDitherPathError
    {Θ D S J : Type} {C : S → Type*} [Fintype D] [DecidableEq D]
    [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (e0 : Θ) (z : D → Fin (T+1) → ℝ) (ε δ τ : ℝ) : ℝ :=
  let f0 := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0)
  let fd := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ)
  sourceHistoryError f0 fd T
    (sourceCorrectedPath f0 σ β (fun w => γ (κ w)) G (e0,z) T)
    (sourceCorrectedPath fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z) T)

theorem sourceDitherPathError_nonneg
    {Θ D S J : Type} {C : S → Type*} [Fintype D] [DecidableEq D]
    [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (e0 : Θ) (z : D → Fin (T+1) → ℝ) (ε δ τ : ℝ) :
    0 ≤ sourceDitherPathError e σ φ T β β' κ γ G e0 z ε δ τ :=
  (sourceHistoryError_bounds _ _ _ _ _).1

/-- Original W2 initialization, finite row-map bounds, and convergence of
the finite reaction tables imply nested smallness of the complete path error. -/
theorem sourceDitherPathError_wasserstein_nested
    {Ω : ℕ → Type*} {Θ D : ℕ → Type} {S : Type} {C : S → Type*} {p : ℕ}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (herow : ∀ n s i, Measurable (fun θ => erow n s θ i))
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (he : ∀ n, Measurable (e n)) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun x : C s → ℝ => ∑ c, (x c)^2) (η s))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0)
    (hp : 0 < p) (γ : (Fin p → S) → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (A : (t : ℕ) → S → ℝ≥0)
    (hφ : ∀ t < T, ∀ s, LipschitzWith (A t s) (φ t s none))
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (βseq : ℕ → (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (hβ : ∀ t < T, Tendsto (βseq · t) atTop (𝓝 (β t)))
    (ε δ : ℕ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hε0 : ∀ k, 0 ≤ ε k) (hδ0 : ∀ k, 0 ≤ δ k)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ q > 0, ∀ ζ > 0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ((μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1))))).real
        {z | q < sourceDitherPathError (erow n) (σ n) φ T β (βseq k)
          (fun w => σ n ∘ w) γ (G n z.1) (e n z.1) z.2 (ε k) (δ k) τ} ≤ ζ := by
  intro q hq ζ hζ
  letI : ∀ n, IsProbabilityMeasure (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))) :=
    fun n => ⟨by simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩
  let ν := fun n => (μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1))))
  let a := ∑ j, γ j
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => hγ _)
  have hga (j : Fin p → S) : γ j ≤ a :=
    Finset.single_le_sum (f := γ) (fun u _ => hγ u) (Finset.mem_univ j)
  obtain ⟨K,Z,hZ,hmaps⟩ := sourceFixedDitherMaps_uniform_controls φ T A hφ
  obtain ⟨B,hB,hβ0,hβseq⟩ := sourceReactionTable_eventually_uniform β βseq T hβ
  let ρ := fun k => sourceReactionTableNorm (fun t r s => β t r s-βseq k t r s) T
  have hρ : Tendsto ρ atTop (𝓝 0) := sourceReactionTableNorm_tendsto_zero β βseq T hβ
  have hstatic := sourceDitherStaticNorm_wasserstein_tight (K := Fin (T+1)) μ σ
    (fun n ω s i => erow n s (e n ω) i) (fun n s i => (herow n s i).comp (he n))
    η hη lam hlam hprop hdim hinit
  obtain ⟨E,hE,hstat⟩ := hstatic (ζ/2) (by positivity)
  have htail : Tendsto (fun n => (Fintype.card (Fin p → S) : ℝ)*
      (2*Real.exp (-(Fintype.card (D n) : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2).const_mul
        (Fintype.card (Fin p → S) : ℝ)
  have hnsmall := htail.eventually (gt_mem_nhds (show (0 : ℝ) < ζ/2 by positivity))
  have heps := hε.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hdel := hδ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hscale := (sourceRegularizationError_tendsto_zero p (Fintype.card (Fin p → S)) T
    a (gaussianTensorThreshold p 1) B E Z τ K ε δ ρ hε hδ hρ).eventually (gt_mem_nhds hq)
  filter_upwards [hβseq,heps,hdel,hscale] with k hk hεk hδk hsk
  filter_upwards [hstat,hnsmall] with n hsn htn
  have hGn : Measurable (fun z : Ω n × (D n → Fin (T+1) → ℝ) => G n z.1) :=
    (hG n).comp measurable_fst
  have hnoisen : (ν n).map (fun z => G n z.1) = standardGaussianVector (Fin p → D n) := by
    change (ν n).map (G n ∘ Prod.fst) = _
    rw [← Measure.map_map (hG n) measurable_fst]
    simpa only [ν, Measure.map_fst_prod, measure_univ, one_smul] using hnoise n
  have ht := sourceFilledDitherPath_error_tail hp (erow n) (σ n) φ T (δ k) (ε k) τ
    β (βseq k) (fun w => σ n ∘ w) γ hγ a ha hga K B E Z (ρ k) hB hZ
    (norm_nonneg _) (hε0 k) hεk.le (hδ0 k) hδk.le hτ hmaps hβ0 hk
    (fun t ht r s => sourceReactionTableNorm_bound (fun t r s => β t r s-βseq k t r s) T t ht r s)
    (ν n) (fun z => G n z.1) hGn hnoisen (fun z => e n z.1) Prod.snd
  have hsub : {z : Ω n × (D n → Fin (T+1) → ℝ) | q <
      sourceDitherPathError (erow n) (σ n) φ T β (βseq k) (fun w => σ n ∘ w)
        γ (G n z.1) (e n z.1) z.2 (ε k) (δ k) τ} ⊆
      {z | sourceRegularizationError p (Fintype.card (Fin p → S)) T a
        (gaussianTensorThreshold p 1) B K E Z τ (ε k) (δ k) (ρ k) <
        sourceDitherPathError (erow n) (σ n) φ T β (βseq k) (fun w => σ n ∘ w)
          γ (G n z.1) (e n z.1) z.2 (ε k) (δ k) τ} := by
    intro z hz
    exact hsk.trans hz
  have hb := (measureReal_mono (μ := ν n) hsub).trans ht
  change (ν n).real _ ≤ ζ
  linarith

end AmpLean
