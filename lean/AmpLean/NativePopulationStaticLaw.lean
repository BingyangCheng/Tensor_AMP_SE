import AmpLean.SourceWassersteinInitialization

/-! The original Euclidean planted--initial law supplies the raw static
coordinate law used in the Gaussian population construction. No additional
integrability premise is introduced by this coordinate conversion. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 900000

noncomputable def nativePopulationStaticLaw {P : Type*} [Fintype P]
    (η : SecondMomentLaw (EuclideanSpace ℝ (P ⊕ P))) : Measure ((P ⊕ P) → ℝ) :=
  η.measure.map (euclideanStaticCoordinates (P ⊕ P)).symm

theorem nativePopulationStaticLaw_probability {P : Type*} [Fintype P]
    (η : SecondMomentLaw (EuclideanSpace ℝ (P ⊕ P))) :
    IsProbabilityMeasure (nativePopulationStaticLaw η) := by
  letI := η.probability
  exact isProbabilityMeasure_map (euclideanStaticCoordinates (P ⊕ P)).symm.continuous.measurable.aemeasurable

instance nativePopulationStaticLaw_isProbabilityMeasure {P : Type*} [Fintype P]
    (η : SecondMomentLaw (EuclideanSpace ℝ (P ⊕ P))) :
    IsProbabilityMeasure (nativePopulationStaticLaw η) := nativePopulationStaticLaw_probability η

theorem nativePopulationStaticLaw_integrable {P : Type*} [Fintype P]
    (η : SecondMomentLaw (EuclideanSpace ℝ (P ⊕ P))) :
    Integrable (fun e => ∑ c, (e c)^2) (nativePopulationStaticLaw η) := by
  have hm : Measurable (fun e : (P ⊕ P) → ℝ => ∑ c, (e c)^2) := by fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable
    (euclideanStaticCoordinates (P ⊕ P)).symm.continuous.measurable.aemeasurable).mpr
  have he (x : EuclideanSpace ℝ (P ⊕ P)) :
      (∑ c, ((euclideanStaticCoordinates (P ⊕ P)).symm x c)^2) = ‖x‖^2 := by
    rw [← euclideanStaticCoordinates_norm_sq]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simpa only [Function.comp_def,he] using η.secondMoment

theorem nativePopulationStaticLaw_recover {P : Type*} [Fintype P]
    (η : SecondMomentLaw (EuclideanSpace ℝ (P ⊕ P))) :
    (nativePopulationStaticLaw η).map (euclideanStaticCoordinates (P ⊕ P)) = η.measure := by
  rw [nativePopulationStaticLaw,Measure.map_map
    (euclideanStaticCoordinates (P ⊕ P)).continuous.measurable
    (euclideanStaticCoordinates (P ⊕ P)).symm.continuous.measurable]
  have he : (euclideanStaticCoordinates (P ⊕ P)) ∘ (euclideanStaticCoordinates (P ⊕ P)).symm = id := by
    funext x
    exact ContinuousLinearEquiv.apply_symm_apply _ x
  rw [he,Measure.map_id]

end AmpLean
