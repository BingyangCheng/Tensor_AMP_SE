import AmpLean.GaussianChronologicalRows
import AmpLean.SourceFinitePopulation
import AmpLean.SourceGaussianPL2Rows
import AmpLean.SourceCausalRowTransfer

/-! A nondegenerate Gaussian row-law step on the actual same-tensor causal
path. Query representations, the population coefficient table, old covariance
consistency, good-Gram probabilities and the sampler row limit are derived
inside the proof from the old row law and the stated source assumptions. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2400000

theorem source_causal_gaussian_pl2_step
    {Ω : ℕ → Type*} {Θ D : ℕ → Type} {S : Type} {C : S → Type*}
    {p : ℕ}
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
    (L : (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (GaussianStackIndex Unit t) ℝ)
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (hφm : ∀ t s l, Measurable (φ t s l))
    (hprefix : ∀ t s l x,
      φ (t + 1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t + 1)) Sum.inl x))
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ)
    (hdm : ∀ t s l, Measurable (dφ t s l))
    (hd : ∀ t s l x w, HasFDerivAt
      (fun v => φ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (x,v)))
      (dφ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (x,w))) w)
    (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (T : ℕ)
    (hrec : ∀ t < T + 1, ∀ s l k, (L (t + 1) s * (L (t + 1) s).transpose)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (L t) lam (φ t)) s l k)
    (A B : S → Option (GaussianStackIndex Unit T) → ℝ≥0)
    (hφ : ∀ s l, LipschitzWith (A s l) (φ T s l))
    (hb : ∀ s l x, ‖dφ T s l x‖₊ ≤ B s l)
    (hP : ∀ s, Matrix.PosDef (fun l k =>
      ∫ x, φ T s l x * φ T s k x ∂euclideanGaussianRowLaw (η s) (L T s)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    let β := fun t r s => sourceGaussianPopulationReaction η (L t) γ lam (φ t) (dφ t) none r s
    let f := fun n => sourceRowQueries (erow n) (σ n) φ
    let H := fun n t => gaussianObservedHistory
      (sourceCausalQueries (sourceCausalReactionQueries (f n) (σ n) β)
        (fun u => γ (σ n ∘ u))) (e n) (G n) t
    (∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourceCorrectedHistoryRow (erow n) (σ n) φ β s T (H n T ω) i)
      (euclideanGaussianRowLaw (η s) (L T s))) →
    ∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourceCorrectedHistoryRow (erow n) (σ n) φ β s (T + 1) (H n (T + 1) ω) i)
      (euclideanGaussianRowLaw (η s) (L (T + 1) s)) := by
  classical
  dsimp only
  let β := fun t r s => sourceGaussianPopulationReaction η (L t) γ lam (φ t) (dφ t) none r s
  let f := fun n => sourceRowQueries (erow n) (σ n) φ
  let fr := fun n => sourceCausalReactionQueries (f n) (σ n) β
  let H := fun n t => gaussianObservedHistory
    (sourceCausalQueries (fr n) (fun u => γ (σ n ∘ u))) (e n) (G n) t
  let Hr := fun s n (θ : GaussianHistory (Θ n) (D n) T) (i : {i : D n // σ n i = s}) =>
    sourceCorrectedHistoryRow (erow n) (σ n) φ β s T θ i
  change (∀ s, PseudoLipschitzTwoRowLimit μ (fun n ω i => Hr s n (H n T ω) i)
    (euclideanGaussianRowLaw (η s) (L T s))) → _
  intro hrow
  letI : ∀ n, Nonempty (D n) := fun n => by
    let s : S := Classical.choice inferInstance
    let i : {i : D n // σ n i = s} := Classical.choice inferInstance
    exact ⟨i.val⟩
  have hf : ∀ n t, Measurable (f n t) := fun n =>
    measurable_sourceRowQueries (erow n) (σ n) φ (herow n) hφm
  have hfr : ∀ n t, Measurable (fr n t) := fun n =>
    measurable_sourceCausalReactionQueries (f n) (σ n) β (hf n)
  have hh : ∀ n t, Measurable (H n t) := fun n t =>
    measurable_gaussianObservedHistory _
      (measurable_sourceCausalQueries (fr n) (hfr n) _) (e n) (G n) (he n) (hG n) t
  let ν := fun n => (μ n).map (H n T)
  letI : ∀ n, IsProbabilityMeasure (ν n) := fun n => isProbabilityMeasure_map (hh n T).aemeasurable
  have hHr : ∀ s n i, Measurable (fun θ => Hr s n θ i) := fun s n i =>
    measurable_sourceCorrectedHistoryRow (erow n) (σ n) φ β (herow n) hφm s T i
  have hrowν : ∀ s, PseudoLipschitzTwoRowLimit ν (Hr s)
      (euclideanGaussianRowLaw (η s) (L T s)) := fun s =>
    (pseudoLipschitzTwoRowLimit_map_iff μ (fun n => H n T) (fun n => hh n T)
      (Hr s) (hHr s) _).mpr (hrow s)
  let F := fun n => sourceCausalQueryMatrix (fr n) T
  let W := fun n => sourceCausalCorrectedRows (f n) (σ n) β T
  have hF : ∀ s n θ (i : {i : D n // σ n i = s}) l,
      F n θ i l = φ T s l (Hr s n θ i) := by
    intro s n θ i l
    rcases i with ⟨i, hi⟩
    subst s
    exact source_corrected_query_row_representation (erow n) (σ n) φ hprefix β T θ i l
  have hW : ∀ s n θ (i : {i : D n // σ n i = s}) r,
      W n θ i r = Hr s n θ i (Sum.inr r) := fun _ _ _ _ _ => rfl
  have hcov := source_causal_population_covariance_upto η L γ lam φ hφm hprefix
    (T + 1) hrec T (Nat.le_succ T)
  have htable := source_causal_population_reaction_table_upto η L γ lam φ hφm hprefix T
    (fun t ht => hrec t (Nat.lt_trans ht (Nat.lt_succ_self T))) dφ hdm hd
  change sourceCausalReactionCoefficients β T =
    sourceGaussianPopulationReaction η (L T) γ lam (φ T) (dφ T) at htable
  obtain ⟨a,b,ha,hab,hbad⟩ := source_query_gram_event_of_pl2 ν σ Hr
    (fun s => euclideanGaussianRowLaw (η s) (L T s)) hrowν (φ T) A hφ F hF
    lam hlam hprop hP
  obtain ⟨Lnext,hnext⟩ := finite_source_gaussian_pl2_row_step hp ν σ Hr hHr η (L T) hη hrowν
    (φ T) (dφ T) A B hφ (hdm T) (hd T) hb F W hF hW lam hlam hprop hP
    γ γmin γmax hmin hγ hcov hdim
  intro s
  let rows := fun n (z : GaussianHistory (Θ n) (D n) T × (D n → ℝ))
      (i : {i : D n // σ n i = s}) =>
    euclideanHistoryEquiv (C s) (Option (GaussianStackIndex Unit T))
      (appendHistoryRow ((euclideanHistoryEquiv (C s) (GaussianStackIndex Unit T)).symm
        (Hr s n z.1 i), Real.sqrt (Fintype.card (D n)) * z.2 i))
  have hmrows : ∀ n i, Measurable (fun z => rows n z i) := by
    intro n i
    apply (euclideanHistoryEquiv (C s) (Option (GaussianStackIndex Unit T))).continuous.measurable.comp
    apply (appendHistoryRow_lipschitz (E := C s → ℝ) (R := GaussianStackIndex Unit T)).continuous.measurable.comp
    exact (((euclideanHistoryEquiv (C s) (GaussianStackIndex Unit T)).symm.continuous.measurable.comp
      ((hHr s n i).comp measurable_fst)).prodMk
        (((measurable_pi_apply i.val).comp measurable_snd).const_mul _))
  let Y := fun n ω (i : {i : D n // σ n i = s}) => rows n (H n T ω, fun j =>
    (Real.sqrt (Fintype.card (D n) : ℝ))⁻¹ *
      (rawToCorrected (sourceCausalReaction (f n) (σ n) β) (T + 1) (H n (T + 1) ω)).2 j) i
  have hactual : PseudoLipschitzTwoRowLimit μ Y (euclideanGaussianRowLaw (η s) (Lnext s)) := by
    apply source_causal_pseudoLipschitzTwoRowLimit μ f hf σ β hp γ γmin γmax hmin hγ
      e G he hG hnoise hind T a b ha hab rows hmrows _ hbad
    simpa only [htable, sourceGaussianPopulationReaction, sourceGaussianQueryOverlap,
      sourceGaussianQueryDerivative] using (hnext s).2.2
  have hnewcov : ∀ r u, (Lnext s * (Lnext s).transpose)
        ((sourceNewQueryIndex _).symm r) ((sourceNewQueryIndex _).symm u) =
      (L (T + 1) s * (L (T + 1) s).transpose) r u := by
    intro r u
    rw [(hnext s).1]
    simpa only [Equiv.apply_symm_apply] using
      (hrec T (Nat.lt_succ_self T) s
        ((sourceNewQueryIndex _).symm r) ((sourceNewQueryIndex _).symm u)).symm
  have hlimit := pseudoLipschitzTwoRowLimit_gaussian_reindex μ Y (η s) (Lnext s) (L (T + 1) s)
    (sourceNewQueryIndex _) hnewcov hactual
  have hY : (fun n ω i => euclideanHistoryReindex (C s) (sourceNewQueryIndex _) (Y n ω i)) =
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourceCorrectedHistoryRow (erow n) (σ n) φ β s (T + 1) (H n (T + 1) ω) i) := by
    funext n ω i
    have hsqrt : Real.sqrt (Fintype.card (D n) : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos))
    have happ := source_corrected_history_append (erow n) (σ n) φ β s T (H n (T + 1) ω) i.val
    have hy : Y n ω i = euclideanHistoryRestrict (C s) (Option (GaussianStackIndex Unit T))
        (GaussianStackIndex Unit (T + 1)) (sourceNewQueryIndex _)
        (sourceCorrectedHistoryRow (erow n) (σ n) φ β s (T + 1) (H n (T + 1) ω) i) := by
      rw [happ]
      change euclideanHistoryEquiv (C s) (Option (GaussianStackIndex Unit T))
          (appendHistoryRow ((euclideanHistoryEquiv (C s) (GaussianStackIndex Unit T)).symm
            (Hr s n (H n T ω) i), Real.sqrt (Fintype.card (D n)) *
              ((Real.sqrt (Fintype.card (D n)))⁻¹ *
                (rawToCorrected (sourceCausalReaction (f n) (σ n) β) (T + 1)
                  (H n (T + 1) ω)).2 i))) = _
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
      rfl
    rw [hy]
    exact euclideanHistoryReindex_restrict (sourceNewQueryIndex (GaussianStackIndex Unit T)) _
  exact (congrArg (fun Z : (n : ℕ) → Ω n → {i : D n // σ n i = s} →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit (T + 1)) =>
    PseudoLipschitzTwoRowLimit μ Z (euclideanGaussianRowLaw (η s) (L (T + 1) s))) hY).mp hlimit

end AmpLean
