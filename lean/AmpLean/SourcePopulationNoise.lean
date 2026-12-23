import AmpLean.SourceMomentProbability
import AmpLean.GaussianScaleTransfer
import AmpLean.SourceHistoryInnovationCoupling

/-! The species-diagonal source innovation can be coupled to its population
version once the weighted overlap history converges. `SourceQueryMoments`
derives the overlap limit from the preceding PL(2) row law. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 800000

theorem totalPSDSqrt_diagonal {D : Type*} [Fintype D] [DecidableEq D]
    (v : D → ℝ) (hv : ∀ i, 0 ≤ v i) :
    totalPSDSqrt (Matrix.diagonal v) = Matrix.diagonal (fun i => Real.sqrt (v i)) := by
  have hV : (Matrix.diagonal v).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hv
  have hS : (Matrix.diagonal (fun i => Real.sqrt (v i))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => Real.sqrt_nonneg _)
  rw [totalPSDSqrt_of_posSemidef _ hV]
  symm
  apply hS.eq_sqrt_of_sq_eq hV
  rw [pow_two, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  exact Real.mul_self_sqrt (hv i)

/-- This identifies the scale sampler with the diagonal principal-root
sampler already used by the source history coupling. -/
theorem sourceInnovationDiagonal_sqrt_sample {D R S : Type*}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hD : (sourceDiagonalCovariance (fun r => q (some r))
      (fun w => γ (σ ∘ w))).PosDef) (g : D → ℝ) :
    (totalPSDSqrt (Matrix.diagonal (fun i => sourceInnovationVariance σ q γ (σ i)))).mulVec g =
      fun i => Real.sqrt (sourceInnovationVariance σ q γ (σ i)) * g i := by
  have hv := Matrix.posSemidef_diagonal_iff.mp (sourceInnovationDiagonal_posSemidef σ q γ hD)
  rw [totalPSDSqrt_diagonal _ hv]
  funext i
  exact Matrix.mulVec_diagonal _ _ _

theorem finite_source_population_noise_probability_limit
    {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (hF : ∀ n, Measurable (F n)) (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r)) Q)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => (∑ i, ((Real.sqrt (sourceInnovationVariance (σ n)
        (fun r j => normalizedQueryMatrix (F n z.1) j r) γ (σ n i)) -
        Real.sqrt (sourceMomentVariance γ Q (σ n i))) * z.2 i)^2) /
        Fintype.card (D n)) 0 := by
  have hc (n : ℕ) : Measurable (fun θ => fun s => Real.sqrt
      (sourceInnovationVariance (σ n) (fun r i => normalizedQueryMatrix (F n θ) i r) γ s)) := by
    have hv := measurable_sourceInnovationVariance (σ n) _
      (measurable_normalizedHistoryQueries (F n) (hF n)) γ
    exact measurable_pi_lambda _ (fun s =>
      Real.continuous_sqrt.measurable.comp ((measurable_pi_apply s).comp hv))
  exact gaussian_species_scale_probability_limit ν σ
    (fun n θ s => Real.sqrt (sourceInnovationVariance (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r) γ s)) hc
    (fun s => Real.sqrt (sourceMomentVariance γ Q s))
    (finite_source_stdDev_probability_limit ν σ F γ Q hQ hK)

end AmpLean
