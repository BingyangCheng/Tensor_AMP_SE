import Mathlib

/-! The general-core covariance map in a fixed output mode. `M` indexes
the complementary modes and `P m` their possibly different channel sets.
Matrices are Euclidean vectors on index pairs, so their norms are exactly
Frobenius norms, not the default supremum norms of function-valued matrices. -/

open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 2000000

section Core
variable {M O : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [∀ m, Fintype (P m)]

noncomputable def coreCovarianceEntry
    (C : O → ((m : M) → P m) → ℝ) (a b : O) :
    ContinuousMultilinearMap ℝ (fun m => EuclideanSpace ℝ (P m × P m)) ℝ :=
  ∑ p, ∑ q, (C a p * C b q) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ M ℝ).compContinuousLinearMap
      (fun m => EuclideanSpace.proj (p m,q m))

noncomputable def coreCovarianceMap
    (C : O → ((m : M) → P m) → ℝ) (α : ℝ) :
    ContinuousMultilinearMap ℝ (fun m => EuclideanSpace ℝ (P m × P m))
      (EuclideanSpace ℝ (O × O)) := by
  classical
  exact ∑ ab : O × O, (coreCovarianceEntry C ab.1 ab.2).smulRight
    (EuclideanSpace.single ab α)

omit [Fintype O] in
theorem coreCovarianceEntry_apply (C : O → ((m : M) → P m) → ℝ)
    (E : (m : M) → EuclideanSpace ℝ (P m × P m)) (a b : O) :
    coreCovarianceEntry C a b E = ∑ p, ∑ q,
      C a p * C b q * ∏ m, E m (p m,q m) := by
  simp [coreCovarianceEntry, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem coreCovarianceMap_apply (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (E : (m : M) → EuclideanSpace ℝ (P m × P m)) (a b : O) :
    coreCovarianceMap C α E (a,b) = α * ∑ p, ∑ q,
      C a p * C b q * ∏ m, E m (p m,q m) := by
  classical
  change (EuclideanSpace.proj (a,b)) (coreCovarianceMap C α E) = _
  simp [coreCovarianceMap, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply, map_sum,
    EuclideanSpace.single_apply, mul_ite, coreCovarianceEntry_apply, mul_comm]

theorem coreCovarianceMap_scale (C : O → ((m : M) → P m) → ℝ) (α : ℝ) :
    coreCovarianceMap C α = α • coreCovarianceMap C 1 := by
  ext E ab
  rcases ab with ⟨a,b⟩
  simp only [ContinuousMultilinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul, coreCovarianceMap_apply, one_mul]

theorem coreCovarianceMap_growth (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (E : (m : M) → EuclideanSpace ℝ (P m × P m)) :
    ‖coreCovarianceMap C α E‖ ≤ |α| * ‖coreCovarianceMap C 1‖ * ∏ m, ‖E m‖ := by
  simpa only [coreCovarianceMap_scale C α, norm_smul, Real.norm_eq_abs] using
    (coreCovarianceMap C α).le_opNorm E

theorem coreCovarianceMap_local_bound (C : O → ((m : M) → P m) → ℝ)
    (α A R : ℝ) (hα : |α| ≤ A) (hR : 0 ≤ R)
    (E F : (m : M) → EuclideanSpace ℝ (P m × P m))
    (hE : ∀ m, ‖E m‖ ≤ R) (hF : ∀ m, ‖F m‖ ≤ R) :
    ‖coreCovarianceMap C α E - coreCovarianceMap C α F‖ ≤
      A * ‖coreCovarianceMap C 1‖ * Fintype.card M * R^(Fintype.card M-1) * ‖E-F‖ := by
  have he : ‖E‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr hE
  have hf : ‖F‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr hF
  have h := (coreCovarianceMap C α).norm_image_sub_le E F
  have hn : ‖coreCovarianceMap C α‖ = |α| * ‖coreCovarianceMap C 1‖ := by
    calc
      _ = ‖α • coreCovarianceMap C 1‖ := congrArg norm (coreCovarianceMap_scale C α)
      _ = _ := by exact_mod_cast (norm_smul α (coreCovarianceMap C 1))
  rw [hn] at h
  apply h.trans
  have hA : 0 ≤ A := (abs_nonneg α).trans hα
  gcongr
  exact max_le he hf

noncomputable def coreReactionMap (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (Q J : (m : M) → EuclideanSpace ℝ (P m × P m)) : EuclideanSpace ℝ (O × O) :=
  ∑ m, (coreCovarianceMap C α).toContinuousLinearMap Q m (J m)

theorem coreCovarianceMap_partial_derivative (C : O → ((m : M) → P m) → ℝ)
    (α : ℝ) (E : (m : M) → EuclideanSpace ℝ (P m × P m))
    (m : M) (H : EuclideanSpace ℝ (P m × P m)) :
    HasFDerivAt (fun U => coreCovarianceMap C α (Function.update E m U))
      ((coreCovarianceMap C α).toContinuousLinearMap E m) H :=
  ((coreCovarianceMap C α).toContinuousLinearMap E m).hasFDerivAt

theorem coreCovarianceMap_partial_bound (C : O → ((m : M) → P m) → ℝ)
    (α : ℝ) (E : (m : M) → EuclideanSpace ℝ (P m × P m))
    (m : M) (H : EuclideanSpace ℝ (P m × P m)) :
    ‖(coreCovarianceMap C α).toContinuousLinearMap E m H‖ ≤
      (|α| * ‖coreCovarianceMap C 1‖) *
        (‖H‖ * ∏ k ∈ Finset.univ.erase m, ‖E k‖) := by
  have h := coreCovarianceMap_growth C α (Function.update E m H)
  have hp : (∏ k, ‖Function.update E m H k‖) =
      ‖H‖ * ∏ k ∈ Finset.univ.erase m, ‖E k‖ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hp] at h
  exact h

theorem coreReactionMap_growth (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (Q J : (m : M) → EuclideanSpace ℝ (P m × P m)) :
    ‖coreReactionMap C α Q J‖ ≤ |α| * ‖coreCovarianceMap C 1‖ *
      ∑ m, ‖J m‖ * ∏ k ∈ Finset.univ.erase m, ‖Q k‖ := by
  calc
    _ ≤ ∑ m, ‖(coreCovarianceMap C α).toContinuousLinearMap Q m (J m)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m, (|α| * ‖coreCovarianceMap C 1‖) *
        (‖J m‖ * ∏ k ∈ Finset.univ.erase m, ‖Q k‖) :=
      Finset.sum_le_sum (fun m _ => coreCovarianceMap_partial_bound C α Q m (J m))
    _ = _ := (Finset.mul_sum ..).symm

end Core
end AmpLean
