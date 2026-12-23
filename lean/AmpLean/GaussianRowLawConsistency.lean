import AmpLean.GaussianEuclideanRows

/-! Gaussian full-row laws depend on the field covariance, not on a
particular factor. Restricting an extended history preserves the static
coordinates and recovers its prescribed old marginal. Singular covariance
matrices are allowed throughout this module. -/

open MeasureTheory

namespace AmpLean

theorem euclideanGaussianRowLaw_eq_of_covariance_eq {C R D E : Type*}
    [Fintype C] [Fintype R] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix R D ℝ) (B : Matrix R E ℝ)
    (h : A * A.transpose = B * B.transpose) :
    euclideanGaussianRowLaw η A = euclideanGaussianRowLaw η B := by
  rw [euclideanGaussianRowLaw_eq_product_map, euclideanGaussianRowLaw_eq_product_map,
    gaussian_linear_image_eq_of_covariance_eq A B h]

theorem euclideanGaussianRowLaw_eq_sqrt {C R D : Type*}
    [Fintype C] [Fintype R] [DecidableEq R] [Fintype D]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix R D ℝ) (K : Matrix R R ℝ) (hK : K.PosSemidef)
    (h : A * A.transpose = K) :
    euclideanGaussianRowLaw η A = euclideanGaussianRowLaw η hK.sqrt := by
  apply euclideanGaussianRowLaw_eq_of_covariance_eq
  have ht : hK.sqrt.transpose = hK.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hK.posSemidef_sqrt.isHermitian
  rw [ht, hK.sqrt_mul_self, h]

noncomputable def euclideanHistoryRestrict (C R T : Type*)
    [Fintype C] [Fintype R] [Fintype T] (ι : R → T)
    (x : EuclideanSpace ℝ (C ⊕ T)) : EuclideanSpace ℝ (C ⊕ R) :=
  euclideanHistoryEquiv C R
    (((euclideanHistoryEquiv C T).symm x).1,
      fun r => ((euclideanHistoryEquiv C T).symm x).2 (ι r))

theorem euclideanGaussianRowLaw_restrict {C R T D : Type*}
    [Fintype C] [Fintype R] [Fintype T] [Fintype D]
    (η : Measure (C → ℝ)) (A : Matrix T D ℝ) (ι : R → T) :
    (euclideanGaussianRowLaw η A).map (euclideanHistoryRestrict C R T ι) =
      euclideanGaussianRowLaw η (fun r d => A (ι r) d) := by
  have hs := (euclideanHistoryEquiv C T).symm.continuous.measurable
  have hm : Measurable (euclideanHistoryRestrict C R T ι) :=
    (euclideanHistoryEquiv C R).continuous.measurable.comp
      ((measurable_fst.comp hs).prodMk
        (measurable_pi_lambda _ (fun r =>
          (measurable_pi_apply (ι r)).comp (measurable_snd.comp hs))))
  unfold euclideanGaussianRowLaw
  rw [Measure.map_map hm (measurable_euclideanGaussianRow A)]
  congr 1

theorem euclideanGaussianRowLaw_old_marginal {C R D E : Type*}
    [Fintype C] [Fintype R] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix (Option R) D ℝ) (B : Matrix R E ℝ)
    (h : ∀ r t, (A * A.transpose) (some r) (some t) = (B * B.transpose) r t) :
    (euclideanGaussianRowLaw η A).map (euclideanHistoryRestrict C R (Option R) some) =
      euclideanGaussianRowLaw η B := by
  rw [euclideanGaussianRowLaw_restrict]
  apply euclideanGaussianRowLaw_eq_of_covariance_eq
  funext r t
  exact h r t

end AmpLean
