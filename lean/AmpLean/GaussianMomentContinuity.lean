import AmpLean.ContinuousPSDSqrt
import AmpLean.GaussianWassersteinCoupling
import AmpLean.WassersteinTwoContinuity
import AmpLean.LipschitzProductMoments

/-! Continuity of the actual Gaussian history row integrals. PSD covariance
limits are allowed to be singular; products of Lipschitz queries are treated
as PL(2) tests, so their second moments are included. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1200000

section Factors
variable {C R D : Type*} [Fintype C] [Fintype R] [Fintype D] [DecidableEq D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (Lseq : ℕ → Matrix R D ℝ) (L : Matrix R D ℝ)
    (hL : Tendsto Lseq atTop (𝓝 L))

include hη hL

theorem gaussianHistory_tendsto_tests (f : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (A : ℝ≥0) (hf : PseudoLipschitzTwoWith A f) :
    Tendsto (fun n => ∫ x, f x ∂euclideanGaussianRowLaw η (Lseq n))
      atTop (𝓝 (∫ x, f x ∂euclideanGaussianRowLaw η L)) :=
  wassersteinTwo_tendsto_tests (fun n => gaussianHistorySecondMomentLaw η (Lseq n) hη)
    (gaussianHistorySecondMomentLaw η L hη)
    (gaussianHistory_wassersteinTwo_tendsto η hη Lseq L hL) f A hf

theorem gaussianHistory_tendsto_lipschitz_product
    (f g : EuclideanSpace ℝ (C ⊕ R) → ℝ) (A B : ℝ≥0)
    (hf : LipschitzWith A f) (hg : LipschitzWith B g) :
    Tendsto (fun n => ∫ x, f x * g x ∂euclideanGaussianRowLaw η (Lseq n))
      atTop (𝓝 (∫ x, f x * g x ∂euclideanGaussianRowLaw η L)) := by
  obtain ⟨M,hM⟩ := lipschitz_product_pseudoLipschitzTwo hf hg
  exact gaussianHistory_tendsto_tests η hη Lseq L hL (fun x => f x * g x) M hM

end Factors

theorem gaussianCovarianceHistory_wassersteinTwo_tendsto {C R : Type*}
    [Fintype C] [Fintype R] [DecidableEq R]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (Kseq : ℕ → Matrix R R ℝ) (K : Matrix R R ℝ)
    (hPSD : ∀ n, (Kseq n).PosSemidef) (hK : Tendsto Kseq atTop (𝓝 K)) :
    Tendsto (fun n => wassersteinTwo
      (gaussianHistorySecondMomentLaw η (totalPSDSqrt (Kseq n)) hη)
      (gaussianHistorySecondMomentLaw η (totalPSDSqrt K) hη)) atTop (𝓝 0) :=
  gaussianHistory_wassersteinTwo_tendsto η hη _ _ (totalPSDSqrt_tendsto Kseq K hPSD hK)

end AmpLean
