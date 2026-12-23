import AmpLean.GaussianRowLawConsistency
import AmpLean.GaussianEuclideanStein

/-! Prefixes of Gaussian row histories preserve moments and expected
derivatives. The derivative identities follow from the chain rule, not
from a coefficient-consistency assumption. Covariances may be singular. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 800000

noncomputable def historyFieldRestrict {R T : Type*} [Fintype R] [Fintype T]
    (ι : R → T) : (T → ℝ) →L[ℝ] (R → ℝ) :=
  ContinuousLinearMap.pi (fun r => ContinuousLinearMap.proj (ι r))

theorem measurable_euclideanHistoryRestrict {C R T : Type*}
    [Fintype C] [Fintype R] [Fintype T] (ι : R → T) :
    Measurable (euclideanHistoryRestrict C R T ι) := by
  have hs := (euclideanHistoryEquiv C T).symm.continuous.measurable
  exact (euclideanHistoryEquiv C R).continuous.measurable.comp
    ((measurable_fst.comp hs).prodMk
      ((historyFieldRestrict ι).continuous.measurable.comp (measurable_snd.comp hs)))

/-- Restricting the covariance is enough to identify a Gaussian prefix
law, irrespective of the factors used to realize either Gaussian vector. -/
theorem euclideanGaussianRowLaw_restrict_eq {C R T D E : Type*}
    [Fintype C] [Fintype R] [Fintype T] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix T D ℝ) (B : Matrix R E ℝ) (ι : R → T)
    (hcov : ∀ r u, (A * A.transpose) (ι r) (ι u) = (B * B.transpose) r u) :
    (euclideanGaussianRowLaw η A).map (euclideanHistoryRestrict C R T ι) =
      euclideanGaussianRowLaw η B := by
  rw [euclideanGaussianRowLaw_restrict]
  apply euclideanGaussianRowLaw_eq_of_covariance_eq
  funext r u
  exact hcov r u

theorem euclideanGaussianRow_integral_restrict {C R T D E : Type*}
    [Fintype C] [Fintype R] [Fintype T] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η]
    (A : Matrix T D ℝ) (B : Matrix R E ℝ) (ι : R → T)
    (hcov : ∀ r u, (A * A.transpose) (ι r) (ι u) = (B * B.transpose) r u)
    (g : EuclideanSpace ℝ (C ⊕ R) → ℝ) (hg : Measurable g) :
    (∫ x, g (euclideanHistoryRestrict C R T ι x) ∂euclideanGaussianRowLaw η A) =
      ∫ x, g x ∂euclideanGaussianRowLaw η B := by
  rw [← euclideanGaussianRowLaw_restrict_eq η A B ι hcov]
  exact (integral_map (measurable_euclideanHistoryRestrict ι).aemeasurable
    hg.aestronglyMeasurable).symm

/-- The derivative of an old query in a longer history is its genuine
old derivative composed with the coordinate restriction. -/
theorem euclidean_history_restrict_derivative {C R T : Type*}
    [Fintype C] [Fintype R] [Fintype T]
    (ι : R → T) (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (dφ : EuclideanSpace ℝ (C ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (dψ : EuclideanSpace ℝ (C ⊕ T) → (T → ℝ) →L[ℝ] ℝ)
    (hd : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryEquiv C R (e,v)))
      (dφ (euclideanHistoryEquiv C R (e,w))) w)
    (hd' : ∀ e w, HasFDerivAt (fun v =>
      φ (euclideanHistoryRestrict C R T ι (euclideanHistoryEquiv C T (e,v))))
      (dψ (euclideanHistoryEquiv C T (e,w))) w)
    (x : EuclideanSpace ℝ (C ⊕ T)) :
    dψ x = (dφ (euclideanHistoryRestrict C R T ι x)).comp (historyFieldRestrict ι) := by
  obtain ⟨⟨e,w⟩,rfl⟩ := (euclideanHistoryEquiv C T).surjective x
  have h := (hd e (historyFieldRestrict ι w)).comp w
    (historyFieldRestrict ι).hasFDerivAt
  exact (hd' e w).unique h

theorem euclidean_history_prefix_derivatives {C R : Type*}
    [Fintype C] [Fintype R] [DecidableEq R]
    (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (dφ : EuclideanSpace ℝ (C ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (dψ : EuclideanSpace ℝ (C ⊕ (R ⊕ Unit)) → ((R ⊕ Unit) → ℝ) →L[ℝ] ℝ)
    (hd : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryEquiv C R (e,v)))
      (dφ (euclideanHistoryEquiv C R (e,w))) w)
    (hd' : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryRestrict C R (R ⊕ Unit)
      Sum.inl (euclideanHistoryEquiv C (R ⊕ Unit) (e,v))))
      (dψ (euclideanHistoryEquiv C (R ⊕ Unit) (e,w))) w)
    (x : EuclideanSpace ℝ (C ⊕ (R ⊕ Unit))) :
    (∀ r, dψ x (Pi.single (Sum.inl r) 1) =
      dφ (euclideanHistoryRestrict C R (R ⊕ Unit) Sum.inl x) (Pi.single r 1)) ∧
      dψ x (Pi.single (Sum.inr ()) 1) = 0 := by
  rw [euclidean_history_restrict_derivative Sum.inl φ dφ dψ hd hd' x]
  constructor
  · intro r
    change dφ _ (historyFieldRestrict Sum.inl (Pi.single (Sum.inl r) 1)) = _
    have he : historyFieldRestrict (R := R) (T := R ⊕ Unit) Sum.inl
        (Pi.single (Sum.inl r) 1) =
        Pi.single r 1 := by
      ext a
      simp [historyFieldRestrict, Pi.single_apply]
    rw [he]
  · change dφ _ (historyFieldRestrict Sum.inl (Pi.single (Sum.inr ()) 1)) = 0
    have hz : historyFieldRestrict (R := R) (T := R ⊕ Unit) Sum.inl
        (Pi.single (Sum.inr ()) 1) = 0 := by
      ext a
      simp [historyFieldRestrict, Pi.single_apply]
    rw [hz, map_zero]

end AmpLean
