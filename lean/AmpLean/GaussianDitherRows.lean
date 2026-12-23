import AmpLean.GaussianDitherMoments

/-! Gaussian dither as actual extra static coordinates of a source row.
Splitting those coordinates from the full Gaussian history gives the exact
independent product law. No field-covariance invertibility is required. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 1400000

theorem measurePreserving_swap_last_two {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : Measure E) (ν : Measure F) (ρ : Measure G)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : (E × F) × G => ((z.1.1,z.2),z.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h1 := (Measure.measurePreserving_swap (μ := μ.prod ν) (ν := ρ))
  have h2 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc ρ μ ν)
  have h3 := (Measure.measurePreserving_swap (μ := ρ) (ν := μ)).prod
    (MeasurePreserving.id ν)
  exact h3.comp (h2.comp h1)

def joinDitherCovariates {C J : Type*} (z : (C → ℝ) × (J → ℝ)) : C ⊕ J → ℝ :=
  Sum.elim z.1 z.2

theorem measurable_joinDitherCovariates {C J : Type*} :
    Measurable (joinDitherCovariates (C := C) (J := J)) := by
  apply measurable_pi_lambda
  intro u
  cases u with
  | inl c => exact (measurable_pi_apply c).comp measurable_fst
  | inr j => exact (measurable_pi_apply j).comp measurable_snd

noncomputable def gaussianDitherCovariateLaw {C J : Type*} [Fintype J]
    (η : Measure (C → ℝ)) : Measure (C ⊕ J → ℝ) :=
  (η.prod (standardGaussianVector J)).map joinDitherCovariates

instance {C J : Type*} [Fintype J] (η : Measure (C → ℝ)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (gaussianDitherCovariateLaw (J := J) η) :=
  isProbabilityMeasure_map measurable_joinDitherCovariates.aemeasurable

theorem gaussianDitherCovariateLaw_secondMoment {C J : Type*} [Fintype C] [Fintype J]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η) :
    Integrable (fun e : C ⊕ J → ℝ => ∑ u, (e u)^2)
      (gaussianDitherCovariateLaw η) := by
  have hm : Measurable (fun e : C ⊕ J → ℝ => ∑ u, (e u)^2) := by fun_prop
  rw [gaussianDitherCovariateLaw]
  apply (integrable_map_measure hm.aestronglyMeasurable
    measurable_joinDitherCovariates.aemeasurable).mpr
  have hfst : MeasurePreserving (Prod.fst : (C → ℝ) × (J → ℝ) → C → ℝ)
      (η.prod (standardGaussianVector J)) η := ⟨measurable_fst, by simp⟩
  have hsnd : MeasurePreserving (Prod.snd : (C → ℝ) × (J → ℝ) → J → ℝ)
      (η.prod (standardGaussianVector J)) (standardGaussianVector J) :=
    ⟨measurable_snd, by simp⟩
  have hi := ((hfst.integrable_comp hη.aestronglyMeasurable).mpr hη).add
    (integrable_finset_sum Finset.univ (fun j _ =>
      ((standardGaussian_memLp (standardGaussianVector_marginal j)).comp_measurePreserving hsnd).integrable_sq))
  simpa only [Function.comp_def, joinDitherCovariates, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr] using hi

noncomputable def euclideanDitherBase (C J R : Type*) [Fintype C] [Fintype J] [Fintype R] :
    EuclideanSpace ℝ ((C ⊕ J) ⊕ R) →L[ℝ] EuclideanSpace ℝ (C ⊕ R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => euclideanHistoryEquiv C R
        ((fun c => x (Sum.inl (Sum.inl c))), fun r => x (Sum.inr r))
      map_add' := by intro x y; ext u; cases u <;> rfl
      map_smul' := by intro a x; ext u; cases u <;> rfl }

noncomputable def euclideanDitherSplit (C J R : Type*) [Fintype C] [Fintype J] [Fintype R]
    (x : EuclideanSpace ℝ ((C ⊕ J) ⊕ R)) : EuclideanSpace ℝ (C ⊕ R) × (J → ℝ) :=
  (euclideanDitherBase C J R x, fun j => x (Sum.inl (Sum.inr j)))

theorem measurable_euclideanDitherSplit {C J R : Type*} [Fintype C] [Fintype J] [Fintype R] :
    Measurable (euclideanDitherSplit C J R) :=
  (euclideanDitherBase C J R).continuous.measurable.prodMk
    (measurable_pi_lambda _ (fun j =>
      (euclidean_coordinate_lipschitz (Sum.inl (Sum.inr j))).continuous.measurable))

theorem euclideanGaussianRow_dither_split {C J R D : Type*}
    [Fintype C] [Fintype J] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ) :
    MeasurePreserving (euclideanDitherSplit C J R)
      (euclideanGaussianRowLaw (gaussianDitherCovariateLaw η) L)
      ((euclideanGaussianRowLaw η L).prod (standardGaussianVector J)) := by
  let f := fun z : (C → ℝ) × (D → ℝ) => euclideanHistoryEquiv C R (z.1,L.mulVec z.2)
  have hf : MeasurePreserving f (η.prod (standardGaussianVector D))
      (euclideanGaussianRowLaw η L) := ⟨measurable_euclideanGaussianRow L,rfl⟩
  have hsplit := (hf.prod (MeasurePreserving.id (standardGaussianVector J))).comp
    (measurePreserving_swap_last_two η (standardGaussianVector J) (standardGaussianVector D))
  refine ⟨measurable_euclideanDitherSplit, ?_⟩
  rw [euclideanGaussianRowLaw, gaussianDitherCovariateLaw]
  have hp := Measure.map_prod_map (η.prod (standardGaussianVector J)) (standardGaussianVector D)
    measurable_joinDitherCovariates measurable_id
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (measurable_euclideanGaussianRow L)
    (measurable_joinDitherCovariates.prodMap measurable_id),
    Measure.map_map measurable_euclideanDitherSplit
      ((measurable_euclideanGaussianRow L).comp (measurable_joinDitherCovariates.prodMap measurable_id))]
  exact hsplit.map_eq

end AmpLean
