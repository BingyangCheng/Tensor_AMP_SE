import AmpLean.MappedLawCoupling
import AmpLean.GaussianEuclideanRows

/-! W2 stability of the actual Gaussian history row laws. A common static row
and common standard Gaussian vector give a cost equal to the squared
Frobenius discrepancy of the covariance factors. Singular factors are allowed. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 1300000

noncomputable def gaussianHistorySecondMomentLaw {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η) :
    SecondMomentLaw (EuclideanSpace ℝ (C ⊕ R)) where
  measure := euclideanGaussianRowLaw η L
  probability := isProbabilityMeasure_map (measurable_euclideanGaussianRow L).aemeasurable
  secondMoment := euclideanGaussianRowLaw_norm_sq_integrable η L hη

theorem euclideanGaussianRows_difference_norm_sq {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (L M : Matrix R D ℝ) (e : C → ℝ) (g : D → ℝ) :
    ‖euclideanHistoryEquiv C R (e,L.mulVec g) -
      euclideanHistoryEquiv C R (e,M.mulVec g)‖^2 = ∑ r, ((L-M).mulVec g r)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    euclideanHistoryEquiv_static, euclideanHistoryEquiv_field, sub_self,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add,
    Matrix.sub_mulVec, Pi.sub_apply]

theorem euclideanGaussianRows_difference_energy {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D] [DecidableEq D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L M : Matrix R D ℝ) :
    (∫ z : (C → ℝ) × (D → ℝ), ‖euclideanHistoryEquiv C R (z.1,L.mulVec z.2) -
      euclideanHistoryEquiv C R (z.1,M.mulVec z.2)‖^2 ∂η.prod (standardGaussianVector D)) =
      ∑ r, ∑ d, (L r d-M r d)^2 := by
  simp only [euclideanGaussianRows_difference_norm_sq]
  have hm : Measurable (fun g : D → ℝ => ∑ r, ((L-M).mulVec g r)^2) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have h := integral_map (μ := η.prod (standardGaussianVector D))
    measurable_snd.aemeasurable hm.aestronglyMeasurable
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at h
  rw [← h]
  exact standardGaussianVector_matrix_energy (L-M)

theorem gaussianHistory_wassersteinTwoSq_le {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D] [DecidableEq D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η) (L M : Matrix R D ℝ) :
    wassersteinTwoSq (gaussianHistorySecondMomentLaw η L hη)
      (gaussianHistorySecondMomentLaw η M hη) ≤ ∑ r, ∑ d, (L r d-M r d)^2 := by
  have h := wassersteinTwoSq_le_joint_energy
    (gaussianHistorySecondMomentLaw η L hη) (gaussianHistorySecondMomentLaw η M hη)
    (η.prod (standardGaussianVector D))
    (fun z => euclideanHistoryEquiv C R (z.1,L.mulVec z.2))
    (fun z => euclideanHistoryEquiv C R (z.1,M.mulVec z.2))
    (measurable_euclideanGaussianRow L) (measurable_euclideanGaussianRow M) rfl rfl
  rwa [euclideanGaussianRows_difference_energy] at h

theorem gaussianHistory_wassersteinTwo_tendsto {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D] [DecidableEq D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (Lseq : ℕ → Matrix R D ℝ) (L : Matrix R D ℝ)
    (hL : Tendsto Lseq atTop (𝓝 L)) :
    Tendsto (fun k => wassersteinTwo (gaussianHistorySecondMomentLaw η (Lseq k) hη)
      (gaussianHistorySecondMomentLaw η L hη)) atTop (𝓝 0) := by
  have hc : Continuous (fun A : Matrix R D ℝ => ∑ r, ∑ d, (A r d-L r d)^2) := by fun_prop
  have he : Tendsto (fun k => ∑ r, ∑ d, (Lseq k r d-L r d)^2) atTop (𝓝 0) := by
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      using hc.continuousAt.tendsto.comp hL
  have hsq := squeeze_zero (fun k => wassersteinTwoSq_nonneg
      (gaussianHistorySecondMomentLaw η (Lseq k) hη) (gaussianHistorySecondMomentLaw η L hη))
    (fun k => gaussianHistory_wassersteinTwoSq_le η hη (Lseq k) L) he
  simpa only [wassersteinTwo, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq

end AmpLean
