import AmpLean.GaussianStein

/-! Gaussian integration by parts on finite product spaces and their linear
images. Integrability hypotheses concern the actual integrands, not the
desired Stein identities. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

section Coordinate
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Separate one coordinate from a finite vector, retaining all other coordinates. -/
def gaussianCoordinateSplit (i : D) :
    (D → ℝ) ≃ᵐ ℝ × ({j : D // j ≠ i} → ℝ) where
  toEquiv := Equiv.funSplitAt i ℝ
  measurable_toFun := (measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (j : D))
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa [Equiv.funSplitAt, Equiv.piSplitAt] using
        (measurable_fst : Measurable (Prod.fst : ℝ × ({j : D // j ≠ i} → ℝ) → ℝ))
    · simpa [Equiv.funSplitAt, Equiv.piSplitAt, h] using
        ((measurable_pi_apply (⟨j, h⟩ : {j : D // j ≠ i})).comp measurable_snd)

/-- A coordinate split sends the product Gaussian measure to the corresponding
independent scalar/rest product measure. -/
theorem gaussianCoordinateSplit_preserving (i : D) :
    MeasurePreserving (gaussianCoordinateSplit i) (standardGaussianVector D)
      ((gaussianReal 0 1).prod (standardGaussianVector {j : D // j ≠ i})) := by
  let e := (gaussianCoordinateSplit i).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, ?_⟩
  change _ = Measure.pi (fun _ : D => gaussianReal 0 1)
  refine (Measure.pi_eq fun s _ => ?_).symm
  have he : e ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (fun j : {j : D // j ≠ i} => s j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      constructor
      · simpa [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt] using h i
      · intro j
        simpa [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt, j.property] using h j
    · rintro ⟨hi, hr⟩ j
      by_cases h : j = i
      · subst j
        simpa [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt] using hi
      · simpa [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt, h] using hr ⟨j, h⟩
  rw [e.measurableEmbedding.map_apply, he, Measure.prod_prod, standardGaussianVector, Measure.pi_pi]
  have hp := Fintype.prod_subtype_mul_prod_subtype (fun j : D => j = i)
    (fun j => gaussianReal 0 1 (s j))
  simpa using hp

/-- Finite-dimensional Gaussian integration by parts in a single coordinate. -/
theorem standardGaussianVector_stein_coordinate (i : D) (f f' : (D → ℝ) → ℝ)
    (hd : ∀ g x, HasDerivAt (fun y => f (Function.update g i y))
      (f' (Function.update g i x)) x)
    (hf : Integrable f (standardGaussianVector D))
    (hf' : Integrable f' (standardGaussianVector D))
    (hxf : Integrable (fun g => g i * f g) (standardGaussianVector D)) :
    ∫ g, g i * f g ∂standardGaussianVector D = ∫ g, f' g ∂standardGaussianVector D := by
  let e := (gaussianCoordinateSplit i).symm
  have hp := (gaussianCoordinateSplit_preserving i).symm
  have hi := (hp.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hi' := (hp.integrable_comp_emb e.measurableEmbedding).mpr hf'
  have hxi := (hp.integrable_comp_emb e.measurableEmbedding).mpr hxf
  rw [← hp.integral_comp' (fun g => g i * f g), ← hp.integral_comp' f']
  change (∫ z, ((fun g => g i * f g) ∘ e) z
      ∂(gaussianReal 0 1).prod (standardGaussianVector {j : D // j ≠ i})) =
    ∫ z, (f' ∘ e) z ∂(gaussianReal 0 1).prod (standardGaussianVector {j : D // j ≠ i})
  rw [integral_prod_symm _ hxi, integral_prod_symm _ hi']
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae, hi'.prod_left_ae, hxi.prod_left_ae] with z hz hz' hxz
  have he (x : ℝ) : e (x, z) = Function.update (e (0, z)) i x := by
    ext j
    by_cases h : j = i
    · subst j
      simp [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt, h]
  have hcoord (x : ℝ) : e (x, z) i = x := by
    simp [e, gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt]
  change Integrable (fun x => e (x, z) i * f (e (x, z))) (gaussianReal 0 1) at hxz
  change (∫ x, e (x, z) i * f (e (x, z)) ∂gaussianReal 0 1) =
    ∫ x, f' (e (x, z)) ∂gaussianReal 0 1
  simp only [hcoord] at hxz ⊢
  apply standardGaussian_stein (f := fun x => f (e (x, z)))
    (f' := fun x => f' (e (x, z))) ?_ hz hz' hxz
  intro x
  have hfun : (fun y => f (e (y, z))) =
      (fun y => f (Function.update (e (0, z)) i y)) := funext fun y => congrArg f (he y)
  rw [hfun]
  dsimp only
  rw [he x]
  exact hd (e (0, z)) x

end Coordinate

section LinearImage
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

omit [Fintype D] [DecidableEq D] in
/-- Expand a linear functional in the coordinate basis. -/
theorem gaussian_functional_coordinates (F : (R → ℝ) →L[ℝ] ℝ) (x : R → ℝ) :
    F x = ∑ r, x r * F (Pi.single r 1) := by
  have he : x = ∑ r, x r • (Pi.single r (1 : ℝ) : R → ℝ) := by
    ext r
    simp [Pi.single_apply]
  conv_lhs => rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Chain rule for a scalar coordinate perturbation before a Gaussian linear image. -/
theorem gaussian_linear_coordinate_derivative (L : Matrix R D ℝ)
    (f : (R → ℝ) → ℝ) (df : (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ w, HasFDerivAt f (df w) w) (g : D → ℝ) (i : D) (x : ℝ) :
    HasDerivAt (fun y => f (L.mulVec (Function.update g i y)))
      (∑ r, L r i * df (L.mulVec (Function.update g i x)) (Pi.single r 1)) x := by
  have hL := ((Matrix.toLin' L).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x
    (hasDerivAt_update g i x)
  have h := (hd (L.mulVec (Function.update g i x))).comp_hasDerivAt x hL
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec_single_one] at h
  rw [gaussian_functional_coordinates] at h
  exact h

/-- Stein's identity for an arbitrary deterministic Gaussian linear image.
No invertibility of its covariance is needed. -/
theorem gaussian_linear_stein (L : Matrix R D ℝ)
    (f : (R → ℝ) → ℝ) (df : (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ w, HasFDerivAt f (df w) w)
    (hf : MemLp (fun g => f (L.mulVec g)) 2 (standardGaussianVector D))
    (hdf : ∀ r, Integrable (fun g => df (L.mulVec g) (Pi.single r 1))
      (standardGaussianVector D)) (r : R) :
    ∫ g, L.mulVec g r * f (L.mulVec g) ∂standardGaussianVector D =
      ∑ s, (L * L.transpose) r s *
        ∫ g, df (L.mulVec g) (Pi.single s 1) ∂standardGaussianVector D := by
  have hx (i : D) : Integrable (fun g => g i * f (L.mulVec g)) (standardGaussianVector D) :=
    (standardGaussian_memLp (standardGaussianVector_marginal i)).integrable_mul hf
  have hs (i : D) := standardGaussianVector_stein_coordinate i
    (fun g => f (L.mulVec g))
    (fun g => ∑ s, L s i * df (L.mulVec g) (Pi.single s 1))
    (fun g x => gaussian_linear_coordinate_derivative L f df hd g i x)
    (hf.integrable (by norm_num))
    (integrable_finset_sum _ (fun s _ => (hdf s).const_mul (L s i))) (hx i)
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => by
    simpa only [mul_assoc] using (hx i).const_mul (L r i))]
  simp_rw [mul_assoc, integral_const_mul, hs,
    integral_finset_sum _ (fun s _ => (hdf s).const_mul _), integral_const_mul,
    Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  ring

end LinearImage

section Moments
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- The entire finite Gaussian vector is square-integrable in the Pi norm. -/
theorem standardGaussianVector_memLp :
    MemLp (fun g : D → ℝ => g) 2 (standardGaussianVector D) := by
  have hi (i : D) := (ContinuousLinearMap.single ℝ (fun _ : D => ℝ) i).comp_memLp'
    (standardGaussian_memLp (standardGaussianVector_marginal i))
  have hsum := memLp_finset_sum Finset.univ (fun i _ => hi i)
  convert hsum using 1
  ext g i
  simp [ContinuousLinearMap.single]

omit [DecidableEq R] in
/-- A Lipschitz row map evaluated at a finite Gaussian linear image has a
second moment, with no zero-at-origin condition. -/
theorem gaussian_linear_lipschitz_memLp (L : Matrix R D ℝ) {f : (R → ℝ) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) :
    MemLp (fun g => f (L.mulVec g)) 2 (standardGaussianVector D) := by
  have hX := (Matrix.toLin' L).toContinuousLinearMap.comp_memLp' standardGaussianVector_memLp
  have hs : LipschitzWith C (fun x => f x - f 0) := by
    intro x y
    simpa only [edist_sub_right] using hf x y
  have hm := hs.comp_memLp (by simp) hX
  have ha := hm.add (memLp_const (f 0))
  convert ha using 1
  ext g
  simp [Function.comp_def, Matrix.toLin'_apply]

/-- Smoothness and a uniform derivative bound discharge all integrability
requirements of the correlated Gaussian Stein identity. -/
theorem gaussian_linear_stein_bounded_derivative (L : Matrix R D ℝ)
    (f : (R → ℝ) → ℝ) (df : (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hd : ∀ w, HasFDerivAt f (df w) w) (hc : Continuous df)
    (hbound : ∀ w, ‖df w‖₊ ≤ C) (r : R) :
    ∫ g, L.mulVec g r * f (L.mulVec g) ∂standardGaussianVector D =
      ∑ s, (L * L.transpose) r s *
        ∫ g, df (L.mulVec g) (Pi.single s 1) ∂standardGaussianVector D := by
  have hlip : LipschitzWith C f := lipschitzWith_of_nnnorm_fderiv_le
    (fun w => (hd w).differentiableAt) (fun w => by rw [(hd w).fderiv]; exact hbound w)
  apply gaussian_linear_stein L f df hd (gaussian_linear_lipschitz_memLp L hlip)
  intro s
  apply (integrable_const (C : ℝ)).mono'
    ((hc.comp (Matrix.toLin' L).toContinuousLinearMap.continuous).clm_apply continuous_const).aestronglyMeasurable
  filter_upwards [] with g
  calc
    ‖df (L.mulVec g) (Pi.single s 1)‖ ≤ ‖df (L.mulVec g)‖ * ‖(Pi.single s 1 : R → ℝ)‖ :=
      (df (L.mulVec g)).le_opNorm _
    _ ≤ C := by
      simp only [Pi.norm_single, norm_one, mul_one]
      exact_mod_cast hbound (L.mulVec g)

end Moments

end AmpLean
