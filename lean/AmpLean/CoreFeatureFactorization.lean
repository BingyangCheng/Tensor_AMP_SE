import AmpLean.CoreCovarianceMap
import AmpLean.NativeMatrixOverlaps

/-! Exact arbitrary-order general-core feature/Gram factorization.
All complementary mode dimensions and channel sets may differ. These
identities are pointwise, including for arrays selected from the disorder. -/

namespace AmpLean
set_option maxHeartbeats 2400000
open scoped Matrix

section Features
variable {M O : Type*} {P I : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O]
    [∀ m, Fintype (P m)] [∀ m, Fintype (I m)]

noncomputable def nativeCoreFeature (C : O → ((m : M) → P m) → ℝ)
    (X : (m : M) → I m → P m → ℝ) (i : (m : M) → I m) (a : O) : ℝ :=
  ∑ p : (m : M) → P m, C a p * ∏ m, X m (i m) (p m)

omit [Fintype O] in
theorem nativeCoreFeature_crossGram_entry (C : O → ((m : M) → P m) → ℝ)
    (X Y : (m : M) → I m → P m → ℝ) (a b : O) :
    (∑ i, nativeCoreFeature C X i a * nativeCoreFeature C Y i b) =
      ∑ p, ∑ q, C a p * C b q * ∏ m, ∑ j, X m j (p m) * Y m j (q m) := by
  simp only [nativeCoreFeature, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  calc
    _ = (C a p * C b q) * ∑ i : (m : M) → I m,
        ∏ m, X m (i m) (p m) * Y m (i m) (q m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := congrArg (fun z : ℝ => (C a p * C b q)*z)
      (Fintype.prod_sum (fun (m : M) (j : I m) => X m j (p m) * Y m j (q m))).symm

theorem coreCovarianceMap_crossGram (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (X Y : (m : M) → I m → P m → ℝ) :
    coreCovarianceMap C α (fun m => nativeCrossGram (X m) (Y m)) =
      α • nativeCrossGram (nativeCoreFeature C X) (nativeCoreFeature C Y) := by
  ext ab
  rcases ab with ⟨a,b⟩
  rw [coreCovarianceMap_apply]
  change α * (∑ p, ∑ q, C a p * C b q *
      ∏ m, ∑ j, X m j (p m) * Y m j (q m)) =
    α * (∑ i, nativeCoreFeature C X i a * nativeCoreFeature C Y i b)
  rw [nativeCoreFeature_crossGram_entry]

theorem coreCovarianceMap_overlap (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (X Y : (m : M) → I m → P m → ℝ) :
    coreCovarianceMap C α (fun m => nativeOverlap (X m) (Y m)) =
      ((∏ m, (Fintype.card (I m) : ℝ)⁻¹) * α) •
        nativeCrossGram (nativeCoreFeature C X) (nativeCoreFeature C Y) := by
  change coreCovarianceMap C α (fun m => (Fintype.card (I m) : ℝ)⁻¹ •
    nativeCrossGram (X m) (Y m)) = _
  rw [(coreCovarianceMap C α).map_smul_univ, coreCovarianceMap_crossGram, smul_smul]

theorem coreCovarianceMap_finite_covariance [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (X Y : (m : M) → I m → P m → ℝ) :
    coreCovarianceMap C ((∏ m, (Fintype.card (I m) : ℝ))/ν)
      (fun m => nativeOverlap (X m) (Y m)) =
      ν⁻¹ • nativeCrossGram (nativeCoreFeature C X) (nativeCoreFeature C Y) := by
  rw [coreCovarianceMap_overlap, Finset.prod_inv_distrib]
  have hc : (∏ m, (Fintype.card (I m) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun m _ => by exact_mod_cast Fintype.card_ne_zero (α := I m))
  congr 1
  field_simp

theorem nativeCrossGram_self_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    (X : Matrix A B ℝ) : Matrix.PosSemidef (fun a b => nativeCrossGram X X (a,b)) := by
  simpa only [nativeCrossGram, WithLp.equiv_symm_pi_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial] using Matrix.posSemidef_conjTranspose_mul_self X

theorem coreCovarianceMap_overlap_posSemidef
    (C : O → ((m : M) → P m) → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (X : (m : M) → I m → P m → ℝ) :
    Matrix.PosSemidef (fun a b =>
      coreCovarianceMap C α (fun m => nativeOverlap (X m) (X m)) (a,b)) := by
  let c := (∏ m, (Fintype.card (I m) : ℝ)⁻¹) * α
  have hc : 0 ≤ c := mul_nonneg
    (Finset.prod_nonneg (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg _))) hα
  have h := nativeCrossGram_self_posSemidef (Matrix.of (nativeCoreFeature C X))
  change Matrix.PosSemidef (Matrix.of (fun a b =>
    nativeCrossGram (nativeCoreFeature C X) (nativeCoreFeature C X) (a,b))) at h
  simp only [coreCovarianceMap_overlap, PiLp.smul_apply]
  change Matrix.PosSemidef (c • Matrix.of (fun a b =>
    nativeCrossGram (nativeCoreFeature C X) (nativeCoreFeature C X) (a,b)))
  refine ⟨?_,fun x => ?_⟩
  · change Matrix.conjTranspose _ = _
    rw [Matrix.conjTranspose_smul, h.1]
    simp
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (h.2 x)

end Features
end AmpLean
