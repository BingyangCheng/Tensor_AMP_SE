import AmpLean.GaussianHistoryPrefix

/-! Query products and expected field derivatives along Gaussian history
prefixes. These identities need covariance consistency, not a particular
Gaussian factor or a positive lower spectral bound. -/

open MeasureTheory

namespace AmpLean

theorem euclideanGaussian_query_product_prefix {C R T D E : Type*}
    [Fintype C] [Fintype R] [Fintype T] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix T D ℝ) (B : Matrix R E ℝ) (ι : R → T)
    (hcov : ∀ r u, (A * A.transpose) (ι r) (ι u) = (B * B.transpose) r u)
    (φ χ : EuclideanSpace ℝ (C ⊕ R) → ℝ) (hφ : Measurable φ) (hχ : Measurable χ) :
    (∫ x, φ (euclideanHistoryRestrict C R T ι x) *
      χ (euclideanHistoryRestrict C R T ι x) ∂euclideanGaussianRowLaw η A) =
      ∫ x, φ x * χ x ∂euclideanGaussianRowLaw η B :=
  euclideanGaussianRow_integral_restrict η A B ι hcov (fun x => φ x * χ x) (hφ.mul hχ)

/-- The expected derivative of an old query is unchanged on every old
coordinate and is zero on the appended coordinate. -/
theorem euclideanGaussian_expected_derivatives_prefix {C R D E : Type*}
    [Fintype C] [Fintype R] [DecidableEq R] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix (R ⊕ Unit) D ℝ) (B : Matrix R E ℝ)
    (hcov : ∀ r u, (A * A.transpose) (Sum.inl r) (Sum.inl u) = (B * B.transpose) r u)
    (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (dφ : EuclideanSpace ℝ (C ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (dψ : EuclideanSpace ℝ (C ⊕ (R ⊕ Unit)) → ((R ⊕ Unit) → ℝ) →L[ℝ] ℝ)
    (hdm : Measurable dφ)
    (hd : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryEquiv C R (e,v)))
      (dφ (euclideanHistoryEquiv C R (e,w))) w)
    (hd' : ∀ e w, HasFDerivAt (fun v =>
      φ (euclideanHistoryRestrict C R (R ⊕ Unit) Sum.inl
        (euclideanHistoryEquiv C (R ⊕ Unit) (e,v))))
      (dψ (euclideanHistoryEquiv C (R ⊕ Unit) (e,w))) w) :
    (∀ r, (∫ x, dψ x (Pi.single (Sum.inl r) 1) ∂euclideanGaussianRowLaw η A) =
      ∫ x, dφ x (Pi.single r 1) ∂euclideanGaussianRowLaw η B) ∧
    (∫ x, dψ x (Pi.single (Sum.inr ()) 1) ∂euclideanGaussianRowLaw η A) = 0 := by
  have hder := euclidean_history_prefix_derivatives φ dφ dψ hd hd'
  constructor
  · intro r
    calc
      _ = ∫ x, dφ (euclideanHistoryRestrict C R (R ⊕ Unit) Sum.inl x)
          (Pi.single r 1) ∂euclideanGaussianRowLaw η A := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => (hder x).1 r)
      _ = _ := euclideanGaussianRow_integral_restrict η A B Sum.inl hcov
        (fun x => dφ x (Pi.single r 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ) : R → ℝ)).continuous.measurable.comp hdm)
  · calc
      _ = ∫ _x, (0 : ℝ) ∂euclideanGaussianRowLaw η A := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => (hder x).2)
      _ = 0 := integral_zero _ _

end AmpLean
