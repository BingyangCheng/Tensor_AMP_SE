import AmpLean.EmpiricalWassersteinContinuity
import AmpLean.SourceProjectedRows

/-! Measurability of the actual source's complete rows and empirical W2
distance to a fixed row law. This supplies measurable probability events
without presupposing any state-evolution convergence. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1800000

section Source
variable {Ω Θ D S : Type} {C : S → Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] [DecidableEq S] [∀ s, Fintype (C s)] {p : ℕ}
    (erow : (s : S) → Θ → D → C s → ℝ)
    (herow : ∀ s i, Measurable (fun θ => erow s θ i)) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (hφ : ∀ t s l, Measurable (φ t s l))
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ : (Fin p → D) → ℝ) (e : Ω → Θ) (G : Ω → (Fin p → D) → ℝ)
    (he : Measurable e) (hG : Measurable G)

include herow hφ he hG

omit [DecidableEq S] in
theorem measurable_sourcePathRow (T : ℕ) (s : S) (i : D) :
    Measurable (fun ω => sourcePathRow erow σ φ β γ (G ω) (e ω) T s i) := by
  let f := sourceRowQueries erow σ φ
  let fr := sourceCausalReactionQueries f σ β
  have hf : ∀ t, Measurable (f t) := measurable_sourceRowQueries erow σ φ herow hφ
  have hfr : ∀ t, Measurable (fr t) := measurable_sourceCausalReactionQueries f σ β hf
  have hh := measurable_gaussianObservedHistory _ (measurable_sourceCausalQueries fr hfr γ)
    e G he hG T
  have hrow := (measurable_sourceCorrectedHistoryRow erow σ φ β herow hφ s T i).comp hh
  simpa only [sourcePathRow, sourceCorrectedPath_eq_observed_sample,
    sourceCorrectedHistoryRow] using hrow

theorem measurable_source_empirical_wassersteinTwo
    (T : ℕ) (s : S) [Nonempty {i : D // σ i = s}]
    (ν : SecondMomentLaw (EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T))) :
    Measurable (fun ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D // σ i = s} =>
        sourcePathRow erow σ φ β γ (G ω) (e ω) T s i)) ν) :=
  measurable_empirical_wassersteinTwo_rows
    (fun ω (i : {i : D // σ i = s}) => sourcePathRow erow σ φ β γ (G ω) (e ω) T s i)
    (fun i => measurable_sourcePathRow erow herow σ φ hφ β γ e G he hG T s i) ν

theorem measurableSet_source_empirical_wassersteinTwo_tail
    (T : ℕ) (s : S) [Nonempty {i : D // σ i = s}]
    (ν : SecondMomentLaw (EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T))) (ε : ℝ) :
    MeasurableSet {ω | ε ≤ wassersteinTwo
      (empiricalSecondMomentLaw (fun i : {i : D // σ i = s} =>
        sourcePathRow erow σ φ β γ (G ω) (e ω) T s i)) ν} :=
  measurableSet_le measurable_const
    (measurable_source_empirical_wassersteinTwo erow herow σ φ hφ β γ e G he hG T s ν)

end Source
end AmpLean
