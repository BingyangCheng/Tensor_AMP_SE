import AmpLean.SourceCausalRows
import AmpLean.RowLawTransport

/-! Isometric relabeling of finite Gaussian history rows. In particular,
Option-indexed new-field outputs can be returned to chronological indices
without changing their PL(2) row law or requiring a preferred square root. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1000000

noncomputable def euclideanHistoryReindex (C : Type*) {R T : Type*}
    [Fintype C] [Fintype R] [Fintype T] (e : R ≃ T) :
    EuclideanSpace ℝ (C ⊕ R) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (C ⊕ T) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sumCongr (Equiv.refl C) e)

theorem euclideanHistoryReindex_eq_restrict {C R T : Type*}
    [Fintype C] [Fintype R] [Fintype T] (e : R ≃ T)
    (x : EuclideanSpace ℝ (C ⊕ R)) :
    euclideanHistoryReindex C e x = euclideanHistoryRestrict C T R e.symm x := by
  ext i
  cases i <;> rfl

theorem euclideanHistoryReindex_restrict {C R T : Type*}
    [Fintype C] [Fintype R] [Fintype T] (e : R ≃ T)
    (x : EuclideanSpace ℝ (C ⊕ T)) :
    euclideanHistoryReindex C e (euclideanHistoryRestrict C R T e x) = x := by
  rw [euclideanHistoryReindex_eq_restrict]
  ext i
  cases i with
  | inl i => rfl
  | inr i =>
      change x (Sum.inr (e (e.symm i))) = x (Sum.inr i)
      rw [e.apply_symm_apply]

theorem euclideanGaussianRowLaw_reindex_eq {C R T D E : Type*}
    [Fintype C] [Fintype R] [Fintype T] [Fintype D] [Fintype E]
    (η : Measure (C → ℝ)) [SFinite η] (A : Matrix R D ℝ) (B : Matrix T E ℝ)
    (e : R ≃ T)
    (hcov : ∀ r u, (A * A.transpose) (e.symm r) (e.symm u) = (B * B.transpose) r u) :
    (euclideanGaussianRowLaw η A).map (euclideanHistoryReindex C e) =
      euclideanGaussianRowLaw η B := by
  have he : (euclideanHistoryReindex C e : _ → _) = euclideanHistoryRestrict C T R e.symm := by
    funext x
    exact euclideanHistoryReindex_eq_restrict e x
  rw [he]
  exact euclideanGaussianRowLaw_restrict_eq η A B e.symm hcov

theorem pseudoLipschitzTwoRowLimit_gaussian_reindex {Ω I : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    {C R T D E : Type*} [Fintype C] [Fintype R] [Fintype T] [Fintype D] [Fintype E]
    (μ : (n : ℕ) → Measure (Ω n))
    (H : (n : ℕ) → Ω n → I n → EuclideanSpace ℝ (C ⊕ R))
    (η : Measure (C → ℝ)) [SFinite η] (A : Matrix R D ℝ) (B : Matrix T E ℝ)
    (e : R ≃ T)
    (hcov : ∀ r u, (A * A.transpose) (e.symm r) (e.symm u) = (B * B.transpose) r u)
    (hrow : PseudoLipschitzTwoRowLimit μ H (euclideanGaussianRowLaw η A)) :
    PseudoLipschitzTwoRowLimit μ (fun n ω i => euclideanHistoryReindex C e (H n ω i))
      (euclideanGaussianRowLaw η B) := by
  have h := pseudoLipschitzTwoRowLimit_linearIsometry μ H _ hrow
    (euclideanHistoryReindex C e).toLinearIsometry
  change PseudoLipschitzTwoRowLimit μ (fun n ω i => euclideanHistoryReindex C e (H n ω i))
    ((euclideanGaussianRowLaw η A).map (euclideanHistoryReindex C e)) at h
  rw [euclideanGaussianRowLaw_reindex_eq η A B e hcov] at h
  exact h

end AmpLean
