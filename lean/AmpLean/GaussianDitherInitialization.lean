import AmpLean.IndependentRowExtension
import AmpLean.SourceWassersteinInitialization
import AmpLean.GaussianDitherRows
import AmpLean.GaussianSquareAverage

/-! Independent finite Gaussian blocks adjoined to the actual static array.
The original Euclidean W2 initialization implies the augmented PL(2) base
used by source induction. This is not an empirical W2 output theorem. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem independentGaussianRows_coordinate_square_limit {Ω D U : ℕ → Type*} {K : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)] [Fintype K]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) (k : K) :
    ProbabilityLimit (fun n => (μ n).prod
      (Measure.pi (fun _ : D n => standardGaussianVector K)))
      (fun n z => finiteRowAverage (fun i => (z.2 (e n i) k)^2)) 1 := by
  have hp (n : ℕ) : MeasurePreserving
      (fun z : Ω n × (D n → K → ℝ) => fun i : U n => z.2 (e n i) k)
      ((μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector K)))
      (standardGaussianVector (U n)) := by
    have hcoord := measurePreserving_pi
      (fun _ : U n => standardGaussianVector K) (fun _ : U n => gaussianReal 0 1)
      (fun _ => (show MeasurePreserving (fun g : K → ℝ => g k)
        (standardGaussianVector K) (gaussianReal 0 1) from
          ⟨measurable_pi_apply k, standardGaussianVector_marginal k⟩))
    have hsnd : MeasurePreserving (Prod.snd : Ω n × (D n → K → ℝ) → D n → K → ℝ)
        ((μ n).prod (Measure.pi (fun _ : D n => standardGaussianVector K)))
        (Measure.pi (fun _ : D n => standardGaussianVector K)) := ⟨measurable_snd, by simp⟩
    exact hcoord.comp ((independentRows_projection (standardGaussianVector K) (e n) (he n)).comp hsnd)
  exact probabilityLimit_measurePreserving _ _ _ hp _
    (fun n => (Finset.measurable_sum _
      (fun i _ => (measurable_pi_apply i).pow_const 2)).const_mul _)
    1 (gaussian_square_average_probability_limit hdim)

theorem independentGaussianRows_energy_limit {Ω D U : ℕ → Type*} {K : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)] [Fintype K]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (μ n).prod
      (Measure.pi (fun _ : D n => standardGaussianVector K)))
      (fun n z => finiteRowAverage (fun i => ∑ k, (z.2 (e n i) k)^2))
      (Fintype.card K : ℝ) := by
  have h := probabilityLimit_pi _ _ (fun _ : K => (1 : ℝ))
    (independentGaussianRows_coordinate_square_limit μ e he hdim)
  have hs := probabilityLimit_continuousAt _ _ _ h (fun x : K → ℝ => ∑ k, x k) (by fun_prop)
  have havg (n : ℕ) (z : Ω n × (D n → K → ℝ)) :
      finiteRowAverage (fun i => ∑ k, (z.2 (e n i) k)^2) =
        ∑ k, finiteRowAverage (fun i => (z.2 (e n i) k)^2) := by
    unfold finiteRowAverage
    rw [Finset.sum_comm, Finset.mul_sum]
  simpa only [havg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] using hs

theorem gaussianDitherCovariateLaw_staticCoordinates {C K : Type*}
    [Fintype C] [Fintype K] [DecidableEq K]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] :
    (gaussianDitherCovariateLaw (J := K) η).map (euclideanStaticCoordinates (C ⊕ K)) =
      euclideanGaussianRowLaw η (1 : Matrix K K ℝ) := by
  rw [gaussianDitherCovariateLaw, Measure.map_map
    (euclideanStaticCoordinates (C ⊕ K)).continuous.measurable measurable_joinDitherCovariates]
  simp only [euclideanGaussianRowLaw, Matrix.one_mulVec]
  rfl

theorem gaussianDither_static_pl2_limit {Ω D U : ℕ → Type*} {C K : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)] [Fintype C] [Fintype K] [DecidableEq K]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (H : (n : ℕ) → Ω n → U n → C → ℝ) (hH : ∀ n i, Measurable (fun ω => H n ω i))
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun x : C → ℝ => ∑ c, (x c)^2) η)
    (hrow : PseudoLipschitzTwoRowLimit μ
      (fun n ω i => euclideanStaticCoordinates C (H n ω i))
      (η.map (euclideanStaticCoordinates C)))
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop) :
    PseudoLipschitzTwoRowLimit (fun n => (μ n).prod
      (Measure.pi (fun _ : D n => standardGaussianVector K)))
      (fun n z i => euclideanStaticCoordinates (C ⊕ K)
        (joinDitherCovariates (H n z.1 i,z.2 (e n i))))
      ((gaussianDitherCovariateLaw (J := K) η).map (euclideanStaticCoordinates (C ⊕ K))) := by
  let ec := euclideanStaticCoordinates C
  have hBL := boundedLipschitzRowLimit_map _ _ _
    (PseudoLipschitzTwoRowLimit.boundedLipschitz _ _ _ hrow) ec.symm _ ec.symm.lipschitz
  rw [Measure.map_map ec.symm.continuous.measurable ec.continuous.measurable] at hBL
  have hec : (ec.symm ∘ ec) = id := by funext x; exact ec.symm_apply_apply x
  simp only [hec, Measure.map_id, ec.symm_apply_apply] at hBL
  have hExt := boundedLipschitzRowLimit_independent_subarray μ (standardGaussianVector K)
    e he H hH η hBL hdim
  have hAug := boundedLipschitzRowLimit_map _ _ _ hExt (euclideanHistoryEquiv C K)
    _ (euclideanHistoryEquiv C K).lipschitz
  have hlaw : (η.prod (standardGaussianVector K)).map (euclideanHistoryEquiv C K) =
      euclideanGaussianRowLaw η (1 : Matrix K K ℝ) := by
    simp only [euclideanGaussianRowLaw, Matrix.one_mulVec]
  rw [hlaw] at hAug
  rw [gaussianDitherCovariateLaw_staticCoordinates]
  letI : IsProbabilityMeasure (euclideanGaussianRowLaw η (1 : Matrix K K ℝ)) :=
    isProbabilityMeasure_map (measurable_euclideanGaussianRow _).aemeasurable
  apply boundedLipschitzRowLimit_pseudoLipschitzTwo _ _ _ hAug
    (euclideanGaussianRowLaw_norm_sq_integrable η _ hη)
  have hold := hrow (fun x => ‖x‖^2) 1 pseudoLipschitzTwo_norm_sq
  rw [integral_map (euclideanStaticCoordinates C).continuous.measurable.aemeasurable
    pseudoLipschitzTwo_norm_sq.continuous.measurable.aestronglyMeasurable] at hold
  simp only [euclideanStaticCoordinates_norm_sq] at hold
  letI : ∀ n, IsProbabilityMeasure (Measure.pi (fun _ : D n => standardGaussianVector K)) :=
    fun n => ⟨by simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩
  have holdLift := probabilityLimit_product_fst (G := fun n => D n → K → ℝ) μ
    (fun n => Measure.pi (fun _ : D n => standardGaussianVector K)) _ _ hold
  have hnoise := independentGaussianRows_energy_limit (K := K) μ e he hdim
  have hsum := probabilityLimit_continuousAt _ _ _
    (probabilityLimit_prod _ _ _ _ _ holdLift hnoise)
    (fun z : ℝ × ℝ => z.1+z.2) (by fun_prop)
  rw [euclideanGaussianRowLaw_norm_sq_integral η _ hη]
  simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply_eq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    euclideanHistoryEquiv_norm_sq, finiteRowAverage, Finset.sum_add_distrib, mul_add] using hsum

theorem gaussianDither_wasserstein_initial_rowLimit {Ω D U : ℕ → Type*} {C K : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    [∀ n, Nonempty (U n)] [Fintype C] [Fintype K] [DecidableEq K]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (H : (n : ℕ) → Ω n → U n → C → ℝ) (hH : ∀ n i, Measurable (fun ω => H n ω i))
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun x : C → ℝ => ∑ c, (x c)^2) η)
    (hdim : Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop)
    (hinit : ProbabilityLimit μ (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => euclideanStaticCoordinates C (H n ω i)))
      (euclideanStaticSecondMomentLaw η hη)) 0) :
    PseudoLipschitzTwoRowLimit (fun n => (μ n).prod
      (Measure.pi (fun _ : D n => standardGaussianVector K)))
      (fun n z i => euclideanHistoryEquiv (C ⊕ K) Empty
        (joinDitherCovariates (H n z.1 i,z.2 (e n i)),0))
      (euclideanGaussianRowLaw (gaussianDitherCovariateLaw (J := K) η)
        (0 : Matrix Empty Empty ℝ)) := by
  have hbase := empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit μ
    (fun n ω i => euclideanStaticCoordinates C (H n ω i))
    (euclideanStaticSecondMomentLaw η hη) hinit
  have hAug := gaussianDither_static_pl2_limit (K := K) μ e he H hH η hη hbase hdim
  have h := pseudoLipschitzTwoRowLimit_linearIsometry _ _ _ hAug
    (euclideanInitialEmbedding (C ⊕ K)).toLinearIsometry
  change PseudoLipschitzTwoRowLimit (fun n => (μ n).prod
    (Measure.pi (fun _ : D n => standardGaussianVector K)))
    (fun n z i => euclideanInitialEmbedding (C ⊕ K) (euclideanStaticCoordinates (C ⊕ K)
      (joinDitherCovariates (H n z.1 i,z.2 (e n i)))))
    (((gaussianDitherCovariateLaw (J := K) η).map (euclideanStaticCoordinates (C ⊕ K))).map
      (euclideanInitialEmbedding (C ⊕ K))) at h
  simpa only [euclideanInitialEmbedding_apply, source_initial_gaussian_law] using h

end AmpLean
