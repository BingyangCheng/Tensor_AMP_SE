import AmpLean.SourcePopulationPSD
import AmpLean.SourceFinitePopulation

/-! A concrete causal population covariance construction, valid also for
singular kernels. A total square root defines every time index; correctness
through a fixed horizon uses regularity only before that horizon. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1200000

section Construction
variable {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ))
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)

noncomputable def sourcePopulationFactor :
    (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (GaussianStackIndex Unit t) ℝ
  | 0 => fun _ => 0
  | t + 1 => fun s =>
      (totalPSDSqrt (sourceFullMomentKernel γ
        (sourceGaussianQueryOverlap η (sourcePopulationFactor t) lam (φ t)) s)).submatrix
          (sourceNewQueryIndex (GaussianStackIndex Unit t)).symm
          (sourceNewQueryIndex (GaussianStackIndex Unit t)).symm

variable [∀ s, IsProbabilityMeasure (η s)]
    (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (hlam : ∀ s, 0 ≤ lam s)

include he hlam

theorem sourcePopulationFactor_covariance (t : ℕ)
    (A : S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ s l, LipschitzWith (A s l) (φ t s l)) (s : S)
    (l k : Option (GaussianStackIndex Unit t)) :
    (sourcePopulationFactor η γ lam φ (t + 1) s *
        (sourcePopulationFactor η γ lam φ (t + 1) s).transpose)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
    sourceFullMomentKernel γ
      (sourceGaussianQueryOverlap η (sourcePopulationFactor η γ lam φ t) lam (φ t)) s l k := by
  let K := sourceFullMomentKernel γ
    (sourceGaussianQueryOverlap η (sourcePopulationFactor η γ lam φ t) lam (φ t)) s
  have hK : K.PosSemidef := sourceGaussianFullMomentKernel_posSemidef η _ he γ lam hlam (φ t) A hφ s
  have ht : hK.sqrt.transpose = hK.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hK.posSemidef_sqrt.isHermitian
  have hroot : totalPSDSqrt K * (totalPSDSqrt K).transpose = K := by
    rw [totalPSDSqrt_of_posSemidef K hK, ht, hK.sqrt_mul_self]
  let e := sourceNewQueryIndex (GaussianStackIndex Unit t)
  change ((totalPSDSqrt K).submatrix e.symm e.symm *
      ((totalPSDSqrt K).submatrix e.symm e.symm).transpose) (e l) (e k) = K l k
  rw [Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (sourceNewQueryIndex (GaussianStackIndex Unit t)).symm.bijective,
    hroot]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem sourcePopulationFactor_prefix
    (hφm : ∀ t s l, Measurable (φ t s l))
    (hprefix : ∀ t s l x,
      φ (t + 1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t + 1)) Sum.inl x))
    (T : ℕ) (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (t : ℕ) (ht : t < T) (s : S) (r u : GaussianStackIndex Unit t) :
    (sourcePopulationFactor η γ lam φ (t + 1) s *
        (sourcePopulationFactor η γ lam φ (t + 1) s).transpose) (Sum.inl r) (Sum.inl u) =
      (sourcePopulationFactor η γ lam φ t s *
        (sourcePopulationFactor η γ lam φ t s).transpose) r u := by
  exact source_causal_population_covariance_prefix_upto η (sourcePopulationFactor η γ lam φ)
    γ lam φ hφm hprefix T
    (fun v hv => sourcePopulationFactor_covariance η γ lam φ he hlam v (A v) (hφ v hv))
    t ht s r u

end Construction
end AmpLean
