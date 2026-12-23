import AmpLean.SourceReactionPrefix
import AmpLean.GaussianEuclideanStein

/-! Population covariance positivity without an empirical-limit assumption.
An arbitrary PSD query Gram is realized as a finite species query array;
the already established same-slot covariance identity then gives positivity
of the source kernel. This includes singular Grams and sparse amplitudes. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1200000

theorem weightedIntegralQueryGram_posSemidef {E J : Type*}
    [MeasurableSpace E] [Fintype J] (μ : Measure E) (φ : J → E → ℝ)
    (hint : ∀ i j, Integrable (fun x => φ i x * φ j x) μ)
    (c : ℝ) (hc : 0 ≤ c) :
    Matrix.PosSemidef (fun i j => c * ∫ x, φ i x * φ j x ∂μ) := by
  classical
  constructor
  · ext i j
    change c * (∫ x, φ j x * φ i x ∂μ) = c * (∫ x, φ i x * φ j x ∂μ)
    congr 1
    apply integral_congr_ae
    filter_upwards [] with x
    exact mul_comm _ _
  · intro z
    have hi (i j : J) : Integrable (fun x => z i * (φ i x * φ j x) * z j) μ :=
      ((hint i j).const_mul (z i)).mul_const (z j)
    have he : (∫ x, (∑ i, z i * φ i x)^2 ∂μ) =
        ∑ i, ∑ j, z i * (∫ x, φ i x * φ j x ∂μ) * z j := by
      calc
        _ = ∫ x, ∑ i, ∑ j, z i * (φ i x * φ j x) * z j ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [integral_finset_sum Finset.univ (fun i _ =>
            integrable_finset_sum Finset.univ (fun j _ => hi i j))]
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finset_sum Finset.univ (fun j _ => hi i j)]
          simp only [integral_mul_const, integral_const_mul]
    have hq : dotProduct (star z)
        (Matrix.mulVec (fun i j => c * ∫ x, φ i x * φ j x ∂μ) z) =
        c * ∫ x, (∑ i, z i * φ i x)^2 ∂μ := by
      rw [he]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hq]
    exact mul_nonneg hc (integral_nonneg (fun x => sq_nonneg _))

theorem speciesCovarianceGradient_posSemidef {J S : Type*}
    [Fintype J] [Fintype S] [DecidableEq S] {p : ℕ}
    (γ : (Fin p → S) → ℝ) (Q : J → J → S → ℝ)
    (hQ : ∀ s, Matrix.PosSemidef (fun i j => Q i j s)) (s : S) :
    Matrix.PosSemidef (fun i j => speciesCovarianceGradient γ (Q i j) s) := by
  classical
  let L := fun s => (hQ s).sqrt
  let q : J → S × Option J → ℝ := fun r i => i.2.elim 0 (fun k => L i.1 r k)
  have hL (v : S) : L v * (L v).transpose = fun r t => Q r t v := by
    have ht : (L v).transpose = L v := by
      simpa only [L, Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
        (hQ v).posSemidef_sqrt.isHermitian
    rw [ht]
    exact (hQ v).sqrt_mul_self
  have hreal : speciesQueryOverlap Prod.fst q = Q := by
    funext r t v
    simp only [speciesQueryOverlap, speciesInner, Fintype.sum_prod_type,
      Fintype.sum_option, q, Option.elim, zero_mul, ite_self, zero_add]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact congrFun (congrFun (hL v) r) t
  have h := sourceSpeciesKernel_posSemidef Prod.fst q γ (s, none)
  rw [hreal] at h
  exact h

theorem sourceGaussianQueryOverlap_posSemidef {R D J S : Type*} {C : S → Type*}
    [Fintype R] [Fintype D] [Fintype J] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (L : S → Matrix R D ℝ)
    (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (A : S → J → ℝ≥0) (hφ : ∀ s l, LipschitzWith (A s l) (φ s l)) (s : S) :
    Matrix.PosSemidef (fun l k => sourceGaussianQueryOverlap η L lam φ l k s) := by
  apply weightedIntegralQueryGram_posSemidef _ _ _ (lam s) (hlam s)
  intro l k
  exact (euclideanGaussianRow_query_memLp (η s) (L s) (he s) (hφ s l)).integrable_mul
    (euclideanGaussianRow_query_memLp (η s) (L s) (he s) (hφ s k))

theorem sourceGaussianFullMomentKernel_posSemidef {R D S : Type*} {C : S → Type*}
    [Fintype R] [Fintype D] [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    {p : ℕ} (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (L : S → Matrix R D ℝ)
    (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (A : S → Option R → ℝ≥0) (hφ : ∀ s l, LipschitzWith (A s l) (φ s l)) (s : S) :
    (sourceFullMomentKernel γ (sourceGaussianQueryOverlap η L lam φ) s).PosSemidef :=
  speciesCovarianceGradient_posSemidef γ _
    (sourceGaussianQueryOverlap_posSemidef η L he lam hlam φ A hφ) s

end AmpLean
