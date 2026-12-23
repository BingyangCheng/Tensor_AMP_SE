import AmpLean.SourcePopulationConstruction

/-! The causal population recursion determines Gaussian row laws uniquely,
not particular matrix factors. The argument is valid for singular kernels
and uses covariance recursions only up to the requested horizon. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1200000

theorem source_population_covariance_law_unique
    {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, SFinite (η s)]
    (L M : (t : ℕ) → S →
      Matrix (GaussianStackIndex Unit t) (GaussianStackIndex Unit t) ℝ)
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ)
    (hL : ∀ t < T, ∀ s l k, (L (t + 1) s * (L (t + 1) s).transpose)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (L t) lam (φ t)) s l k)
    (hM : ∀ t < T, ∀ s l k, (M (t + 1) s * (M (t + 1) s).transpose)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (M t) lam (φ t)) s l k) :
    ∀ t ≤ T, ∀ s, euclideanGaussianRowLaw (η s) (L t s) =
      euclideanGaussianRowLaw (η s) (M t s) := by
  intro t
  induction t with
  | zero =>
      intro _ s
      apply euclideanGaussianRowLaw_eq_of_covariance_eq
      funext r
      exact r.elim
  | succ t ih =>
      intro ht s
      have hq : sourceGaussianQueryOverlap η (L t) lam (φ t) =
          sourceGaussianQueryOverlap η (M t) lam (φ t) := by
        funext l k v
        unfold sourceGaussianQueryOverlap
        rw [ih (by omega) v]
      apply euclideanGaussianRowLaw_eq_of_covariance_eq
      funext r u
      obtain ⟨l, rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective r
      obtain ⟨k, rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective u
      rw [hL t (by omega), hM t (by omega), hq]

theorem sourcePopulationFactor_law_unique
    {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (M : (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (GaussianStackIndex Unit t) ℝ)
    (hM : ∀ t < T, ∀ s l k, (M (t + 1) s * (M (t + 1) s).transpose)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (M t) lam (φ t)) s l k) :
    ∀ t ≤ T, ∀ s, euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ t s) =
      euclideanGaussianRowLaw (η s) (M t s) :=
  source_population_covariance_law_unique η (sourcePopulationFactor η γ lam φ) M γ lam φ T
    (fun t ht => sourcePopulationFactor_covariance η γ lam φ he hlam t (A t) (hφ t ht)) hM

end AmpLean
