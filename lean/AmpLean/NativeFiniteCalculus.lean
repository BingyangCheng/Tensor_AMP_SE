import AmpLean.CoreFeatureFactorization
import AmpLean.GaussianModel

/-! Exact signal and deterministic Gaussian covariance identities for the
general-core native recursion. The Gaussian claims in this module are for
fixed arrays, not conditional covariance claims for adaptive AMP iterates. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 2200000

section Native
variable {M O I₀ : Type*} {P I : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O]
    [∀ m, Fintype (P m)] [∀ m, Fintype (I m)]

noncomputable def nativeLatentTensor (C : O → ((m : M) → P m) → ℝ)
    (A₀ : I₀ → O → ℝ) (A : (m : M) → I m → P m → ℝ)
    (i₀ : I₀) (i : (m : M) → I m) : ℝ :=
  ∑ a, ∑ p, C a p * A₀ i₀ a * ∏ m, A m (i m) (p m)

omit [∀ m, Fintype (I m)] in
theorem nativeLatentTensor_features (C : O → ((m : M) → P m) → ℝ)
    (A₀ : I₀ → O → ℝ) (A : (m : M) → I m → P m → ℝ)
    (i₀ : I₀) (i : (m : M) → I m) :
    nativeLatentTensor C A₀ A i₀ i = ∑ a, A₀ i₀ a * nativeCoreFeature C A i a := by
  simp only [nativeLatentTensor, nativeCoreFeature, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem nativeSignal_factorization [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (A₀ : I₀ → O → ℝ) (A X : (m : M) → I m → P m → ℝ)
    (i₀ : I₀) (b : O) :
    ν⁻¹ * (∑ i, nativeLatentTensor C A₀ A i₀ i * nativeCoreFeature C X i b) =
      ∑ a, A₀ i₀ a *
        coreCovarianceMap C ((∏ m, (Fintype.card (I m) : ℝ))/ν)
          (fun m => nativeOverlap (A m) (X m)) (a,b) := by
  rw [coreCovarianceMap_finite_covariance]
  simp only [nativeLatentTensor_features, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change ν⁻¹ * (∑ i, A₀ i₀ a * nativeCoreFeature C A i a * nativeCoreFeature C X i b) =
    A₀ i₀ a * (ν⁻¹ * ∑ i, nativeCoreFeature C A i a * nativeCoreFeature C X i b)
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

noncomputable def nativeGaussianField (C : O → ((m : M) → P m) → ℝ)
    (ν : ℝ) (X : (m : M) → I m → P m → ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) (i₀ : I₀) (a : O) : ℝ :=
  (Real.sqrt ν)⁻¹ * ∑ i, nativeCoreFeature C X i a * G (i₀,i)

noncomputable def nativeGaussianCoefficient [DecidableEq I₀]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (X : (m : M) → I m → P m → ℝ) (i₀ : I₀) (a : O)
    (j : I₀ × ((m : M) → I m)) : ℝ :=
  if j.1=i₀ then (Real.sqrt ν)⁻¹ * nativeCoreFeature C X j.2 a else 0

omit [Fintype O] in
theorem nativeGaussianField_linear [Fintype I₀] [DecidableEq I₀]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (X : (m : M) → I m → P m → ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) (i₀ : I₀) (a : O) :
    nativeGaussianField C ν X G i₀ a =
      ∑ j, nativeGaussianCoefficient C ν X i₀ a j * G j := by
  classical
  simp [nativeGaussianField, nativeGaussianCoefficient, Fintype.sum_prod_type,
    ite_mul, ← mul_assoc, Finset.mul_sum]

omit [Fintype O] in
theorem nativeGaussianField_mean [Fintype I₀]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (X : (m : M) → I m → P m → ℝ) (i₀ : I₀) (a : O) :
    ∫ G, nativeGaussianField C ν X G i₀ a
      ∂standardGaussianVector (I₀ × ((m : M) → I m)) = 0 := by
  classical
  simp_rw [nativeGaussianField_linear]
  exact standardGaussianVector_linear_mean _

omit [Fintype O] in
theorem nativeGaussianField_cross_moment [Fintype I₀] [DecidableEq I₀]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ) (hν : 0 ≤ ν)
    (X Y : (m : M) → I m → P m → ℝ) (i₀ j₀ : I₀) (a b : O) :
    (∫ G, nativeGaussianField C ν X G i₀ a * nativeGaussianField C ν Y G j₀ b
      ∂standardGaussianVector (I₀ × ((m : M) → I m))) =
    if i₀=j₀ then ν⁻¹ * ∑ i, nativeCoreFeature C X i a * nativeCoreFeature C Y i b else 0 := by
  classical
  simp_rw [nativeGaussianField_linear]
  rw [standardGaussianVector_linear_cross_moment]
  have hs : (Real.sqrt ν)⁻¹ ^ 2 = ν⁻¹ := by rw [inv_pow, Real.sq_sqrt hν]
  by_cases hij : i₀=j₀
  · subst j₀
    simp only [nativeGaussianCoefficient, Fintype.sum_prod_type,
      ite_mul, mul_ite, mul_zero, zero_mul, if_true]
    simp only [ite_self, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hs]
    ring
  · have hz (j : I₀ × ((m : M) → I m)) :
        nativeGaussianCoefficient C ν X i₀ a j * nativeGaussianCoefficient C ν Y j₀ b j = 0 := by
      dsimp only [nativeGaussianCoefficient]
      split_ifs with h h'
      · exact False.elim (hij (h.symm.trans h'))
      all_goals simp
    simp only [hz, Finset.sum_const_zero, if_neg hij]

theorem nativeGaussianField_covariance [Fintype I₀] [DecidableEq I₀]
    [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ) (hν : 0 ≤ ν)
    (X Y : (m : M) → I m → P m → ℝ) (i₀ j₀ : I₀) (a b : O) :
    (∫ G, nativeGaussianField C ν X G i₀ a * nativeGaussianField C ν Y G j₀ b
      ∂standardGaussianVector (I₀ × ((m : M) → I m))) =
    if i₀=j₀ then coreCovarianceMap C ((∏ m, (Fintype.card (I m) : ℝ))/ν)
      (fun m => nativeOverlap (X m) (Y m)) (a,b) else 0 := by
  rw [nativeGaussianField_cross_moment C ν hν, coreCovarianceMap_finite_covariance]
  rfl

end Native
end AmpLean
