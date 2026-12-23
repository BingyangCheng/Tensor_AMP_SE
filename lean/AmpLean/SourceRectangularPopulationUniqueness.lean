import AmpLean.SourcePopulationUniqueness

/-! Uniqueness of source Gaussian population laws with arbitrary finite
factor dimensions at each clock. Equality concerns the joint row laws,
including static covariates, rather than preferred matrix square roots. -/

open MeasureTheory
open scoped NNReal
namespace AmpLean
set_option maxHeartbeats 1600000

theorem source_rectangular_population_covariance_law_unique
    {S : Type} {C : S → Type*} {D E : ℕ → Type*}
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    [∀ t, Fintype (D t)] [∀ t, Fintype (E t)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, SFinite (η s)]
    (A : (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (D t) ℝ)
    (B : (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (E t) ℝ)
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ)
    (hA : ∀ t < T, ∀ s l k, (A (t+1) s*(A (t+1) s).transpose)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
        sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (A t) lam (φ t)) s l k)
    (hB : ∀ t < T, ∀ s l k, (B (t+1) s*(B (t+1) s).transpose)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
        sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (B t) lam (φ t)) s l k) :
    ∀ t ≤ T, ∀ s, euclideanGaussianRowLaw (η s) (A t s) =
      euclideanGaussianRowLaw (η s) (B t s) := by
  intro t
  induction t with
  | zero =>
      intro _ s
      apply euclideanGaussianRowLaw_eq_of_covariance_eq
      funext r
      exact r.elim
  | succ t ih =>
      intro ht s
      have hq : sourceGaussianQueryOverlap η (A t) lam (φ t) =
          sourceGaussianQueryOverlap η (B t) lam (φ t) := by
        funext l k v
        unfold sourceGaussianQueryOverlap
        rw [ih (by omega) v]
      apply euclideanGaussianRowLaw_eq_of_covariance_eq
      funext r u
      obtain ⟨l,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective r
      obtain ⟨k,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective u
      rw [hA t (by omega),hB t (by omega),hq]

theorem sourcePopulationFactor_law_eq_rectangular
    {S : Type} {C : S → Type*} {D : ℕ → Type*}
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)] [∀ t, Fintype (D t)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (L : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (L t s l) (φ t s l))
    (B : (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (D t) ℝ)
    (hB : ∀ t < T, ∀ s l k, (B (t+1) s*(B (t+1) s).transpose)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
        sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (B t) lam (φ t)) s l k) :
    ∀ t ≤ T, ∀ s, euclideanGaussianRowLaw (η s) (sourcePopulationFactor η γ lam φ t s) =
      euclideanGaussianRowLaw (η s) (B t s) :=
  source_rectangular_population_covariance_law_unique η (sourcePopulationFactor η γ lam φ) B
    γ lam φ T (fun t ht => sourcePopulationFactor_covariance η γ lam φ he hlam t (L t) (hφ t ht)) hB

end AmpLean
