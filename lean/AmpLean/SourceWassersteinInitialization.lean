import AmpLean.EmpiricalWassersteinRows
import AmpLean.GaussianChronologicalRows

/-! The source initialization is the original static row array, with an empty
field history. Euclidean coordinate conversion and an isometric empty-history
embedding turn its W2 hypothesis into the existing PL(2) induction base. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 1200000

noncomputable def euclideanStaticCoordinates (C : Type*) [Fintype C] :
    (C → ℝ) ≃L[ℝ] EuclideanSpace ℝ C :=
  (WithLp.linearEquiv 2 ℝ (C → ℝ)).symm.toContinuousLinearEquiv

theorem euclideanStaticCoordinates_norm_sq {C : Type*} [Fintype C] (e : C → ℝ) :
    ‖euclideanStaticCoordinates C e‖^2 = ∑ c, (e c)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

noncomputable def euclideanStaticSecondMomentLaw {C : Type*} [Fintype C]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η) :
    SecondMomentLaw (EuclideanSpace ℝ C) where
  measure := η.map (euclideanStaticCoordinates C)
  probability := isProbabilityMeasure_map (euclideanStaticCoordinates C).continuous.measurable.aemeasurable
  secondMoment := by
    have hm : Measurable (fun x : EuclideanSpace ℝ C => ‖x‖^2) := by fun_prop
    apply (integrable_map_measure hm.aestronglyMeasurable
      (euclideanStaticCoordinates C).continuous.measurable.aemeasurable).mpr
    simpa only [Function.comp_def, euclideanStaticCoordinates_norm_sq] using hη

noncomputable def euclideanInitialEmbedding (C : Type*) [Fintype C] :
    EuclideanSpace ℝ C ≃ₗᵢ[ℝ] EuclideanSpace ℝ (C ⊕ Empty) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sumEmpty C Empty).symm

theorem euclideanInitialEmbedding_apply {C : Type*} [Fintype C] (e : C → ℝ) :
    euclideanInitialEmbedding C (euclideanStaticCoordinates C e) =
      euclideanHistoryEquiv C Empty (e, 0) := by
  ext i
  cases i with
  | inl c => rfl
  | inr r => exact r.elim

theorem source_initial_gaussian_law {C : Type*} [Fintype C]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] :
    (η.map (euclideanStaticCoordinates C)).map (euclideanInitialEmbedding C) =
      euclideanGaussianRowLaw η (0 : Matrix Empty Empty ℝ) := by
  rw [Measure.map_map (euclideanInitialEmbedding C).continuous.measurable
    (euclideanStaticCoordinates C).continuous.measurable]
  have he : (fun z : (C → ℝ) × (Empty → ℝ) =>
      euclideanHistoryEquiv C Empty (z.1, (0 : Matrix Empty Empty ℝ).mulVec z.2)) =
      ((euclideanInitialEmbedding C) ∘ (euclideanStaticCoordinates C)) ∘ Prod.fst := by
    funext z
    simp only [Function.comp_apply, euclideanInitialEmbedding_apply, Matrix.zero_mulVec]
  rw [euclideanGaussianRowLaw, he, ← Measure.map_map
    ((euclideanInitialEmbedding C).continuous.measurable.comp
      (euclideanStaticCoordinates C).continuous.measurable) measurable_fst]
  simp only [Measure.map_fst_prod, measure_univ, one_smul]

theorem source_wasserstein_initial_rowLimit
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {C : Type*} [Fintype C]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (H : (n : ℕ) → Ω n → I n → C → ℝ)
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (hw : ProbabilityLimit P (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => euclideanStaticCoordinates C (H n ω i)))
      (euclideanStaticSecondMomentLaw η hη)) 0) :
    PseudoLipschitzTwoRowLimit P
      (fun n ω i => euclideanHistoryEquiv C Empty (H n ω i, 0))
      (euclideanGaussianRowLaw η (0 : Matrix Empty Empty ℝ)) := by
  have hi := empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit P
    (fun n ω i => euclideanStaticCoordinates C (H n ω i))
    (euclideanStaticSecondMomentLaw η hη) hw
  have h := pseudoLipschitzTwoRowLimit_linearIsometry P _ _ hi
    (euclideanInitialEmbedding C).toLinearIsometry
  change PseudoLipschitzTwoRowLimit P
    (fun n ω i => euclideanInitialEmbedding C (euclideanStaticCoordinates C (H n ω i)))
    ((η.map (euclideanStaticCoordinates C)).map (euclideanInitialEmbedding C)) at h
  simpa only [euclideanInitialEmbedding_apply, source_initial_gaussian_law] using h

end AmpLean
