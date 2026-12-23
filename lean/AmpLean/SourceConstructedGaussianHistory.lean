import AmpLean.SourceCausalGaussianHistory
import AmpLean.SourcePopulationUniqueness

/-! Actual source history convergence with its population factors constructed
from the maps and static row laws. This result assumes a PL(2) initial row
law and positive definite population query Grams. `SourceDitherPath` supplies
these inputs for the auxiliary queries. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2000000

theorem source_constructed_gaussian_pl2_history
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
    (T : ℕ) (A B : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (hb : ∀ t < T, ∀ s l x, ‖dφ t s l x‖₊ ≤ B t s l)
    (hP : ∀ t < T, ∀ s, Matrix.PosDef (fun l k =>
      ∫ x, φ t s l x * φ t s k x
        ∂euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ t s)))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    let L := sourcePopulationFactor η γ lam φ
    let β := fun t r s => sourceGaussianPopulationReaction η (L t) γ lam (φ t) (dφ t) none r s
    let f := fun n => sourceRowQueries (erow n) (σ n) φ
    let H := fun n t => gaussianObservedHistory
      (sourceCausalQueries (sourceCausalReactionQueries (f n) (σ n) β)
        (fun u => γ (σ n ∘ u))) (e n) (G n) t
    (∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourceCorrectedHistoryRow (erow n) (σ n) φ β s 0 (H n 0 ω) i)
      (euclideanGaussianRowLaw (η s) (L 0 s))) →
    ∀ s, PseudoLipschitzTwoRowLimit μ
      (fun n ω (i : {i : D n // σ n i = s}) =>
        sourceCorrectedHistoryRow (erow n) (σ n) φ β s T (H n T ω) i)
      (euclideanGaussianRowLaw (η s) (L T s)) := by
  dsimp only
  exact source_causal_gaussian_pl2_history μ σ erow herow e G he hG hnoise hind η hη
    (sourcePopulationFactor η γ lam φ) lam hlam hprop φ hφm hprefix dφ hdm hd
    hp γ γmin γmax hmin hγ T
    (fun t ht => sourcePopulationFactor_covariance η γ lam φ hη (fun s => (hlam s).le)
      t (A t) (hφ t ht)) A B hφ hb hP hdim

end AmpLean
