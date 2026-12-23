import AmpLean.SourceConstructedGaussianHistory
import AmpLean.SourceDitherClock
import AmpLean.GaussianDitherInitialization
import AmpLean.IndependentAugmentation

/-! Fixed-horizon SE for the actual source with positive query dither.
The independent Gaussian coordinates are constructed on a product extension
of the original sample space. They give the initial row law and positive
definite population query Grams. `SourceFilledDitherPath` uses the Gaussian
fill to meet the positive amplitude hypothesis. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2600000

noncomputable def sourceFixedDitherMaps {S : Type} {C : S → Type*} [∀ s, Fintype (C s)]
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ) (T : ℕ) (δ : ℝ) :=
  fun t s l => sourceDitherRowMap (φ t s l) (Real.sqrt δ) (sourceDitherTime T t l)

noncomputable def sourceFixedDitherDerivatives {S : Type} {C : S → Type*} [∀ s, Fintype (C s)]
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ) (T : ℕ) :=
  fun t s l x => dφ t s l (euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit t) x)

def sourceDitherStaticRows {Θ I S : Type} {C : S → Type*} (K : Type)
    (erow : (s : S) → Θ → I → C s → ℝ)
    (s : S) (z : Θ × (I → K → ℝ)) (i : I) : C s ⊕ K → ℝ :=
  joinDitherCovariates (erow s z.1 i,z.2 i)

/-- The full corrected-history PL(2) conclusion for the explicitly augmented
source path, using the population factors and reactions of that same path. -/
def SourceDitherPL2History
    {Ω : ℕ → Type*} {Θ D : ℕ → Type} {S : Type} {C : S → Type*} {p : ℕ}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (μ : (n : ℕ) → Measure (Ω n)) (σ : (n : ℕ) → D n → S)
    (erow : (n : ℕ) → (s : S) → Θ n → D n → C s → ℝ)
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (η : (s : S) → Measure (C s → ℝ)) (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ) (T : ℕ) (δ : ℝ) : Prop :=
  let ηd := fun s => gaussianDitherCovariateLaw (J := Fin (T+1)) (η s)
  let φd := sourceFixedDitherMaps φ T δ
  let dd := sourceFixedDitherDerivatives dφ T
  let L := sourceDitherPopulationFactor η γ lam φ (sourceDitherTime T) δ
  let β := fun t r s => sourceGaussianPopulationReaction ηd (L t) γ lam (φd t) (dd t) none r s
  let erowd := fun n => sourceDitherStaticRows (Fin (T+1)) (erow n)
  let f := fun n => sourceRowQueries (erowd n) (σ n) φd
  let H := fun n t => gaussianObservedHistory
    (sourceCausalQueries (sourceCausalReactionQueries (f n) (σ n) β)
      (fun u => γ (σ n ∘ u)))
    (fun z : Ω n × (D n → Fin (T+1) → ℝ) => (e n z.1,z.2)) (fun z => G n z.1) t
  ∀ s, PseudoLipschitzTwoRowLimit
    (fun n => (μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))))
    (fun n z (i : {i : D n // σ n i = s}) =>
      sourceCorrectedHistoryRow (erowd n) (σ n) φd β s T (H n T z) i)
    (euclideanGaussianRowLaw (ηd s) (L T s))

theorem source_dither_gaussian_pl2_history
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
    (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (T : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (A B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (hb : ∀ t < T, ∀ s l x, ‖dφ t s l x‖₊ ≤ B t s l)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hinit : ∀ s, ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D n // σ n i = s} =>
        euclideanStaticCoordinates (C s) (erow n s (e n ω) i)))
      (euclideanStaticSecondMomentLaw (η s) (hη s))) 0) :
    SourceDitherPL2History μ σ erow e G η γ lam φ dφ T δ := by
  let μd := fun n => (μ n).prod
    (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1))))
  let ηd := fun s => gaussianDitherCovariateLaw (J := Fin (T+1)) (η s)
  let φd := sourceFixedDitherMaps φ T δ
  let dd := sourceFixedDitherDerivatives dφ T
  let erowd := fun n => sourceDitherStaticRows (Fin (T+1)) (erow n)
  let ed := fun n (z : Ω n × (D n → Fin (T+1) → ℝ)) => (e n z.1,z.2)
  let Gd := fun n (z : Ω n × (D n → Fin (T+1) → ℝ)) => G n z.1
  let Ad := fun t s l => A t s l *
    ‖euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit t)‖₊ + ‖Real.sqrt δ‖₊
  letI : ∀ n, IsProbabilityMeasure
      (Measure.pi (fun _ : D n => standardGaussianVector (Fin (T+1)))) :=
    fun n => ⟨by simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩
  letI : ∀ n, IsProbabilityMeasure (μd n) := fun n => by dsimp [μd]; infer_instance
  letI : ∀ s, IsProbabilityMeasure (ηd s) := fun s => by dsimp [ηd]; infer_instance
  letI : ∀ n, Nonempty (D n) := fun n =>
    ⟨(Classical.choice (inferInstance : Nonempty {i : D n // σ n i = Classical.choice
      (inferInstance : Nonempty S)})).val⟩
  have hedrow (n : ℕ) (s : S) (i : D n) : Measurable (fun z => erowd n s z i) :=
    measurable_joinDitherCovariates.comp
      (((herow n s i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hed (n : ℕ) : Measurable (ed n) := (he n).comp measurable_fst |>.prodMk measurable_snd
  have hGd (n : ℕ) : Measurable (Gd n) := (hG n).comp measurable_fst
  have hnoised (n : ℕ) : (μd n).map (Gd n) = standardGaussianVector (Fin p → D n) := by
    change (μd n).map (G n ∘ Prod.fst) = _
    rw [← Measure.map_map (hG n) measurable_fst]
    simpa only [μd, Measure.map_fst_prod, measure_univ, one_smul] using hnoise n
  have hindd (n : ℕ) : IndepFun (ed n) (Gd n) (μd n) :=
    indepFun_adjoin_independent (μ n) _ (e n) (G n) (he n) (hG n) (hind n)
  have hφdm (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) : Measurable (φd t s l) :=
    ((hφm t s l).comp (euclideanDitherBase (C s) (Fin (T+1))
      (GaussianStackIndex Unit t)).continuous.measurable).add
      (measurable_const.mul (euclidean_coordinate_lipschitz
        (Sum.inl (Sum.inr (sourceDitherTime T t l)))).continuous.measurable)
  have hddm (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) : Measurable (dd t s l) :=
    (hdm t s l).comp (euclideanDitherBase (C s) (Fin (T+1))
      (GaussianStackIndex Unit t)).continuous.measurable
  have hPd (t : ℕ) (ht : t < T) (s : S) : Matrix.PosDef (fun l k =>
      ∫ x, φd t s l x * φd t s k x
        ∂euclideanGaussianRowLaw (ηd s) (sourcePopulationFactor ηd γ lam φd t s)) := by
    have h := sourceGaussianDitherQueryOverlap_posDef η hη
      (sourcePopulationFactor ηd γ lam φd t) (fun _ => 1) (φ t) (A t) (hφ t ht)
      (sourceDitherTime T t) (sourceDitherTime_injective T t ht.le) δ hδ (fun _ => zero_lt_one) s
    simpa only [sourceGaussianQueryOverlap, Matrix.of_apply, one_mul] using h
  have hpath := source_constructed_gaussian_pl2_history μd σ erowd hedrow ed Gd hed hGd
    hnoised hindd ηd (fun s => gaussianDitherCovariateLaw_secondMoment (η s) (hη s))
    lam hlam hprop φd hφdm (sourceDitherRowMaps_prefix T δ φ hprefix)
    dd hddm (fun t s l => sourceDitherRowMap_history_derivative (φ t s l) (dφ t s l)
      (hd t s l) (Real.sqrt δ) (sourceDitherTime T t l))
    hp γ γmin γmax hmin hγ T Ad B
    (fun t ht s l => sourceDitherRowMap_lipschitz (hφ t ht s l) (Real.sqrt δ)
      (sourceDitherTime T t l))
    (fun t ht s l x => hb t ht s l _) hPd hdim
  apply hpath
  intro s
  apply gaussianDither_wasserstein_initial_rowLimit μ
    (fun n (i : {i : D n // σ n i = s}) => i.val) (fun n => Subtype.val_injective)
    (fun n ω (i : {i : D n // σ n i = s}) => erow n s (e n ω) i)
    (fun n i => (herow n s i).comp (he n)) (η s) (hη s)
  · apply subarray_card_tendsto_atTop (lam s) (hlam s) _ hdim
    simpa only [sourceSpeciesProportion_eq_card] using hprop s
  · exact hinit s

end AmpLean
