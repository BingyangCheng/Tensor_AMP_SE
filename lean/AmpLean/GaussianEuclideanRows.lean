import AmpLean.EuclideanHistoryRows
import AmpLean.PseudoLipschitzMoments

/-! Second moments of the actual Euclidean encoding of a static covariate
and a Gaussian field history. Static coordinates need only second moments. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

noncomputable def euclideanGaussianRowLaw {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) (L : Matrix R D ℝ) : Measure (EuclideanSpace ℝ (C ⊕ R)) :=
  (η.prod (standardGaussianVector D)).map
    (fun z => euclideanHistoryEquiv C R (z.1, L.mulVec z.2))

theorem measurable_euclideanGaussianRow {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D] (L : Matrix R D ℝ) :
    Measurable (fun z : (C → ℝ) × (D → ℝ) =>
      euclideanHistoryEquiv C R (z.1, L.mulVec z.2)) :=
  (euclideanHistoryEquiv C R).continuous.measurable.comp
    (measurable_fst.prodMk ((measurable_matrix_mulVec L).comp measurable_snd))

theorem euclideanGaussianRowLaw_eq_product_map {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [SFinite η] (L : Matrix R D ℝ) :
    euclideanGaussianRowLaw η L =
      (η.prod ((standardGaussianVector D).map L.mulVec)).map (euclideanHistoryEquiv C R) := by
  have h := Measure.map_prod_map η (standardGaussianVector D) measurable_id
    (measurable_matrix_mulVec L)
  rw [Measure.map_id] at h
  rw [h, Measure.map_map (euclideanHistoryEquiv C R).continuous.measurable
    (measurable_id.prodMap (measurable_matrix_mulVec L))]
  rfl

theorem gaussian_product_field_moment {E R D : Type*} [MeasurableSpace E]
    [Fintype R] [Fintype D] (η : Measure E) [IsProbabilityMeasure η]
    (L : Matrix R D ℝ) (r t : R) :
    (∫ z : E × (D → ℝ), L.mulVec z.2 r * L.mulVec z.2 t
      ∂η.prod (standardGaussianVector D)) = (L * L.transpose) r t := by
  classical
  have hm : Measurable (fun g => L.mulVec g r * L.mulVec g t) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have h := integral_map (μ := η.prod (standardGaussianVector D))
    measurable_snd.aemeasurable hm.aestronglyMeasurable
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at h
  rw [← h]
  exact standardGaussianVector_linear_cross_moment (L r) (L t)

theorem euclideanGaussianRowLaw_field_moment {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ) (r t : R) :
    (∫ x : EuclideanSpace ℝ (C ⊕ R), x (Sum.inr r) * x (Sum.inr t)
      ∂euclideanGaussianRowLaw η L) = (L * L.transpose) r t := by
  rw [euclideanGaussianRowLaw, integral_map (measurable_euclideanGaussianRow L).aemeasurable
    (pseudoLipschitzTwo_coordinate_product (Sum.inr r) (Sum.inr t)).continuous.measurable.aestronglyMeasurable]
  simp only [euclideanHistoryEquiv_field]
  exact gaussian_product_field_moment η L r t

theorem euclideanGaussianRowLaw_norm_sq_integrable {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (he : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η) :
    Integrable (fun x : EuclideanSpace ℝ (C ⊕ R) => ‖x‖^2)
      (euclideanGaussianRowLaw η L) := by
  have hfst : MeasurePreserving (Prod.fst : (C → ℝ) × (D → ℝ) → C → ℝ)
      (η.prod (standardGaussianVector D)) η := ⟨measurable_fst, by simp⟩
  have hsnd : MeasurePreserving (Prod.snd : (C → ℝ) × (D → ℝ) → D → ℝ)
      (η.prod (standardGaussianVector D)) (standardGaussianVector D) :=
    ⟨measurable_snd, by simp⟩
  rw [euclideanGaussianRowLaw]
  apply (integrable_map_measure (pseudoLipschitzTwo_norm_sq.continuous.measurable.aestronglyMeasurable)
    (measurable_euclideanGaussianRow L).aemeasurable).mpr
  change Integrable (fun z : (C → ℝ) × (D → ℝ) =>
    ‖euclideanHistoryEquiv C R (z.1, L.mulVec z.2)‖^2) _
  simp only [euclideanHistoryEquiv_norm_sq]
  exact ((hfst.integrable_comp he.aestronglyMeasurable).mpr he).add
      (integrable_finset_sum Finset.univ (fun r _ =>
        ((standardGaussianVector_matrix_memLp L r).comp_measurePreserving hsnd).integrable_sq))

theorem euclideanGaussianRowLaw_norm_sq_integral {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (he : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η) :
    (∫ x : EuclideanSpace ℝ (C ⊕ R), ‖x‖^2 ∂euclideanGaussianRowLaw η L) =
      (∫ e, ∑ c, (e c)^2 ∂η) + ∑ r, (L * L.transpose) r r := by
  have hfst : MeasurePreserving (Prod.fst : (C → ℝ) × (D → ℝ) → C → ℝ)
      (η.prod (standardGaussianVector D)) η := ⟨measurable_fst, by simp⟩
  have hsnd : MeasurePreserving (Prod.snd : (C → ℝ) × (D → ℝ) → D → ℝ)
      (η.prod (standardGaussianVector D)) (standardGaussianVector D) :=
    ⟨measurable_snd, by simp⟩
  have hi (r : R) : Integrable (fun z : (C → ℝ) × (D → ℝ) => (L.mulVec z.2 r)^2)
      (η.prod (standardGaussianVector D)) :=
    ((standardGaussianVector_matrix_memLp L r).comp_measurePreserving hsnd).integrable_sq
  have heProd : Integrable (fun z : (C → ℝ) × (D → ℝ) => ∑ c, (z.1 c)^2)
      (η.prod (standardGaussianVector D)) :=
    (hfst.integrable_comp he.aestronglyMeasurable).mpr he
  rw [euclideanGaussianRowLaw, integral_map (measurable_euclideanGaussianRow L).aemeasurable
    pseudoLipschitzTwo_norm_sq.continuous.measurable.aestronglyMeasurable]
  simp only [euclideanHistoryEquiv_norm_sq]
  rw [integral_add heProd
    (integrable_finset_sum Finset.univ (fun r _ => hi r)),
    integral_finset_sum Finset.univ (fun r _ => hi r)]
  have hstatic : (∫ z : (C → ℝ) × (D → ℝ), ∑ c, (z.1 c)^2
      ∂η.prod (standardGaussianVector D)) = ∫ e, ∑ c, (e c)^2 ∂η := by
    have hm : Measurable (fun e : C → ℝ => ∑ c, (e c)^2) := by fun_prop
    have h := integral_map (μ := η.prod (standardGaussianVector D))
      measurable_fst.aemeasurable hm.aestronglyMeasurable
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using h.symm
  rw [hstatic]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simpa only [pow_two] using gaussian_product_field_moment η L r r

end AmpLean
