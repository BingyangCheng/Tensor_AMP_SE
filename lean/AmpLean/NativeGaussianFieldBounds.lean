import AmpLean.NativeTensorContraction

/-! Uniform bounds for the general-core native Gaussian field in its
actual rectangular normalized Frobenius norm. -/

namespace AmpLean
set_option maxHeartbeats 2200000

noncomputable def nativeMatrixColumn {A B : Type*} [Fintype A]
    (X : A → B → ℝ) (b : B) : EuclideanSpace ℝ A :=
  (WithLp.equiv 2 (A → ℝ)).symm (fun i => X i b)

theorem nativeMatrixColumn_norm_bound {A B : Type*} [Fintype A] [Fintype B]
    (X : A → B → ℝ) (b : B) :
    ‖nativeMatrixColumn X b‖ ≤ ‖matrixEuclidean X‖ := by
  have hs : ‖nativeMatrixColumn X b‖^2 ≤ ‖matrixEuclidean X‖^2 := by
    rw [matrixEuclidean_norm_sq]
    simp only [nativeMatrixColumn, PiLp.norm_sq_eq_of_L2,
      WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun a _ => sq_nonneg (X i a)) (Finset.mem_univ b)
  nlinarith [norm_nonneg (nativeMatrixColumn X b), norm_nonneg (matrixEuclidean X)]

theorem matrixEuclidean_norm_le_sum_columns {A B : Type*} [Fintype A] [Fintype B]
    (X : A → B → ℝ) :
    ‖matrixEuclidean X‖ ≤ ∑ b, ‖nativeMatrixColumn X b‖ := by
  have he : ‖matrixEuclidean X‖^2 = ∑ b, ‖nativeMatrixColumn X b‖^2 := by
    rw [matrixEuclidean_norm_sq]
    simp only [nativeMatrixColumn, PiLp.norm_sq_eq_of_L2,
      WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_comm
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun b => ‖nativeMatrixColumn X b‖) (fun _ _ => norm_nonneg _)
  rw [← he] at h
  have hp : 0 ≤ ∑ b, ‖nativeMatrixColumn X b‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [norm_nonneg (matrixEuclidean X)]

theorem matrixEuclidean_normalized {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] (X : A → B → ℝ) :
    ‖matrixEuclidean X‖ = Real.sqrt (Fintype.card A : ℝ) * normalizedFrobenius X := by
  have hc : Real.sqrt (Fintype.card A : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos (α := A))).ne'
  dsimp [normalizedFrobenius]
  field_simp

universe u
section Field
variable {M O : Type*} {I₀ : Type u} {I : M → Type u} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [Fintype I₀]
    [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]

noncomputable def nativeCoreL1 (C : O → ((m : M) → P m) → ℝ) : ℝ :=
  ∑ a, ∑ p, |C a p|

theorem nativeCoreL1_nonneg (C : O → ((m : M) → P m) → ℝ) :
    0 ≤ nativeCoreL1 C := by unfold nativeCoreL1; positivity

omit [Fintype O] in
theorem nativeGaussianField_column (C : O → ((m : M) → P m) → ℝ)
    (ν : ℝ) (X : (m : M) → I m → P m → ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) (a : O) :
    nativeMatrixColumn (nativeGaussianField C ν X G) a =
      (Real.sqrt ν)⁻¹ • ∑ p, C a p •
        nativeTensorContraction G (fun m => nativeMatrixColumn (X m) (p m)) := by
  ext i₀
  change nativeGaussianField C ν X G i₀ a = (EuclideanSpace.proj i₀)
    ((Real.sqrt ν)⁻¹ • ∑ p, C a p •
      nativeTensorContraction G (fun m => nativeMatrixColumn (X m) (p m)))
  simp only [map_smul, map_sum, smul_eq_mul]
  change (Real.sqrt ν)⁻¹ * (∑ i, (∑ p, C a p * ∏ m, X m (i m) (p m)) * G (i₀,i)) =
    (Real.sqrt ν)⁻¹ * (∑ p, C a p * (∑ i, G (i₀,i) * ∏ m, X m (i m) (p m)))
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem nativeGaussianField_norm_bound (C : O → ((m : M) → P m) → ℝ)
    (ν : ℝ) (X : (m : M) → I m → P m → ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) :
    ‖matrixEuclidean (nativeGaussianField C ν X G)‖ ≤
      (Real.sqrt ν)⁻¹ * nativeCoreL1 C * ‖nativeTensorForm G‖ *
        ∏ m, ‖matrixEuclidean (X m)‖ := by
  have hc (a : O) : ‖nativeMatrixColumn (nativeGaussianField C ν X G) a‖ ≤
      (Real.sqrt ν)⁻¹ * (∑ p, |C a p|) * ‖nativeTensorForm G‖ *
        ∏ m, ‖matrixEuclidean (X m)‖ := by
    rw [nativeGaussianField_column, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc
      _ ≤ (Real.sqrt ν)⁻¹ * ∑ p, ‖C a p •
          nativeTensorContraction G (fun m => nativeMatrixColumn (X m) (p m))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Real.sqrt ν)⁻¹ * ∑ p, |C a p| *
          (‖nativeTensorForm G‖ * ∏ m, ‖matrixEuclidean (X m)‖) := by
        gcongr with p
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact (nativeTensorContraction_norm_bound G _).trans
          (mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
              (fun m _ => nativeMatrixColumn_norm_bound (X m) (p m)))
            (norm_nonneg _))
      _ = _ := by rw [← Finset.sum_mul]; ring
  calc
    _ ≤ ∑ a, ‖nativeMatrixColumn (nativeGaussianField C ν X G) a‖ :=
      matrixEuclidean_norm_le_sum_columns _
    _ ≤ ∑ a, (Real.sqrt ν)⁻¹ * (∑ p, |C a p|) * ‖nativeTensorForm G‖ *
        ∏ m, ‖matrixEuclidean (X m)‖ := Finset.sum_le_sum (fun a _ => hc a)
    _ = _ := by simp only [nativeCoreL1, Finset.mul_sum, Finset.sum_mul]

noncomputable def nativeFieldDimensionScale (ν : ℝ) : ℝ :=
  (Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ * (Real.sqrt ν)⁻¹ *
    ∏ m, Real.sqrt (Fintype.card (I m) : ℝ)

omit [DecidableEq M] in
theorem nativeFieldDimensionScale_nonneg (ν : ℝ) :
    0 ≤ nativeFieldDimensionScale (I₀ := I₀) (I := I) ν := by
  unfold nativeFieldDimensionScale
  positivity

theorem nativeGaussianField_normalized_bound [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ)
    (ν : ℝ) (X : (m : M) → I m → P m → ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) :
    normalizedFrobenius (nativeGaussianField C ν X G) ≤
      nativeFieldDimensionScale (I₀ := I₀) (I := I) ν *
        nativeCoreL1 C * ‖nativeTensorForm G‖ * ∏ m, normalizedFrobenius (X m) := by
  have h := mul_le_mul_of_nonneg_left (nativeGaussianField_norm_bound C ν X G)
    (inv_nonneg.mpr (Real.sqrt_nonneg (Fintype.card I₀ : ℝ)))
  change normalizedFrobenius (nativeGaussianField C ν X G) ≤ _ at h
  simp_rw [matrixEuclidean_normalized] at h
  rw [Finset.prod_mul_distrib] at h
  convert h using 1
  unfold nativeFieldDimensionScale
  ring

end Field
end AmpLean
