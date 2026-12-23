import AmpLean.DependentMultilinearNet
import AmpLean.GaussianLinearTail

/-! The injective norm of a genuinely rectangular tensor, with a separate
Euclidean input space for every mode. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

noncomputable def rectangularTensorForm {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    (A : ((m : M) → I m) → ℝ) :
    ContinuousMultilinearMap ℝ (fun m => EuclideanSpace ℝ (I m)) ℝ :=
  ∑ w : (m : M) → I m, A w •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ M ℝ).compContinuousLinearMap
      (fun m => EuclideanSpace.proj (w m))

theorem rectangularTensorForm_apply {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    (A : ((m : M) → I m) → ℝ) (q : (m : M) → EuclideanSpace ℝ (I m)) :
    rectangularTensorForm A q = ∑ w, A w * ∏ m, q m (w m) := by
  simp [rectangularTensorForm, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem continuous_rectangularTensorForm {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)] :
    Continuous (rectangularTensorForm (M := M) (I := I)) := by
  unfold rectangularTensorForm
  fun_prop

theorem rectangularTensorForm_variance_bound {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    (γ : ((m : M) → I m) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ w, |γ w| ≤ a)
    (q : (m : M) → EuclideanSpace ℝ (I m)) (hq : ∀ m, ‖q m‖ ≤ 1) :
    (∑ w, (γ w * ∏ m, q m (w m))^2) ≤ a^2 := by
  have hprod : (∑ w : (m : M) → I m, ∏ m, (q m (w m))^2) = ∏ m, ‖q m‖^2 := by
    calc
      _ = ∏ m : M, ∑ i : I m, (q m i)^2 :=
        (Fintype.prod_sum (fun (m : M) (i : I m) => (q m i)^2)).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro m hm
        simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ w : (m : M) → I m, a^2 * ∏ m, (q m (w m))^2 := by
      apply Finset.sum_le_sum
      intro w hw
      rw [mul_pow, Finset.prod_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).mpr (hγ w)
    _ = a^2 * ∏ m, ‖q m‖^2 := by rw [← Finset.mul_sum, hprod]
    _ ≤ a^2 * 1 := by
      gcongr
      exact Finset.prod_le_one (fun _ _ => sq_nonneg _)
        (fun m _ => by nlinarith [norm_nonneg (q m), hq m])
    _ = a^2 := mul_one _

theorem rectangularTensorForm_gaussian_tail {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    (γ : ((m : M) → I m) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ w, |γ w| ≤ a)
    (q : (m : M) → EuclideanSpace ℝ (I m)) (hq : ∀ m, ‖q m‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (standardGaussianVector ((m : M) → I m)).real
      {G | t < ‖rectangularTensorForm (fun w => γ w * G w) q‖} ≤
      2 * Real.exp (-t^2 / (2 * a^2)) := by
  have h := standardGaussianVector_linear_abs_tail
    (fun w : (m : M) → I m => γ w * ∏ m, q m (w m)) ⟨a^2, sq_nonneg a⟩
    (rectangularTensorForm_variance_bound γ a ha hγ q hq) t ht
  simpa only [rectangularTensorForm_apply, Real.norm_eq_abs,
    mul_right_comm, NNReal.coe_mk] using h

end AmpLean
