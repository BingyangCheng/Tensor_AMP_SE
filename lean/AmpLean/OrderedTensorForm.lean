import AmpLean.MultilinearNet
import AmpLean.GaussianLinearTail

/-! The ordered tensor as a genuine continuous multilinear form on Euclidean
vectors. Its operator norm is the injective norm used in the source-field
localization argument, not the Frobenius norm of the tensor array. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

noncomputable def orderedTensorForm {D : Type*} [Fintype D] {p : ℕ}
    (A : (Fin p → D) → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => EuclideanSpace ℝ D) ℝ :=
  ∑ w : Fin p → D, A w •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
      (fun k => EuclideanSpace.proj (w k))

theorem orderedTensorForm_apply {D : Type*} [Fintype D] {p : ℕ}
    (A : (Fin p → D) → ℝ) (q : Fin p → EuclideanSpace ℝ D) :
    orderedTensorForm A q = ∑ w : Fin p → D, A w * ∏ k, q k (w k) := by
  simp [orderedTensorForm, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem continuous_orderedTensorForm {D : Type*} [Fintype D] {p : ℕ} :
    Continuous (orderedTensorForm (D := D) (p := p)) := by
  unfold orderedTensorForm
  fun_prop

theorem orderedTensorForm_variance_bound {D : Type*} [Fintype D] {p : ℕ}
    (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ w, |γ w| ≤ a)
    (q : Fin p → EuclideanSpace ℝ D) (hq : ∀ k, ‖q k‖ ≤ 1) :
    (∑ w : Fin p → D, (γ w * ∏ k, q k (w k))^2) ≤ a^2 := by
  have hprod : (∑ w : Fin p → D, ∏ k, (q k (w k))^2) = ∏ k, ‖q k‖^2 := by
    calc
      _ = ∏ k : Fin p, ∑ i : D, (q k i)^2 :=
        (Fintype.prod_sum (fun (k : Fin p) (i : D) => (q k i)^2)).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro k hk
        simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ w : Fin p → D, a^2 * ∏ k, (q k (w k))^2 := by
      apply Finset.sum_le_sum
      intro w hw
      rw [mul_pow, Finset.prod_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).mpr (hγ w)
    _ = a^2 * ∏ k, ‖q k‖^2 := by rw [← Finset.mul_sum, hprod]
    _ ≤ a^2 * 1 := by
      gcongr
      exact Finset.prod_le_one (fun _ _ => sq_nonneg _) (fun k _ => by nlinarith [norm_nonneg (q k), hq k])
    _ = a^2 := mul_one _

theorem orderedTensorForm_gaussian_tail {D : Type*} [Fintype D] {p : ℕ}
    (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ w, |γ w| ≤ a)
    (q : Fin p → EuclideanSpace ℝ D) (hq : ∀ k, ‖q k‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (standardGaussianVector (Fin p → D)).real
      {G | t < ‖orderedTensorForm (fun w => γ w * G w) q‖} ≤
      2 * Real.exp (-t^2 / (2 * a^2)) := by
  have h := standardGaussianVector_linear_abs_tail
    (fun w : Fin p → D => γ w * ∏ k, q k (w k)) ⟨a^2, sq_nonneg a⟩
    (orderedTensorForm_variance_bound γ a ha hγ q hq) t ht
  simpa only [orderedTensorForm_apply, Real.norm_eq_abs, mul_right_comm, NNReal.coe_mk] using h

end AmpLean
