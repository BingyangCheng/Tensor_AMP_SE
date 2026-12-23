import AmpLean.NativeUniformField

/-! The actual core-contracted Gaussian field as a continuous multilinear
map. Its norm and bounded-ball difference estimates use the same tensor
event, with the native mode normalization kept explicit. -/

namespace AmpLean
set_option maxHeartbeats 2400000
universe u

noncomputable def nativeNormalizedMatrix {A B : Type*} [Fintype A] [Fintype B]
    (X : A → B → ℝ) : EuclideanSpace ℝ (A × B) :=
  (Real.sqrt (Fintype.card A : ℝ))⁻¹ • matrixEuclidean X

theorem nativeNormalizedMatrix_norm {A B : Type*} [Fintype A] [Fintype B]
    (X : A → B → ℝ) :
    ‖nativeNormalizedMatrix X‖ = normalizedFrobenius X := by
  simp only [nativeNormalizedMatrix, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), normalizedFrobenius]

theorem nativeNormalizedMatrix_sub {A B : Type*} [Fintype A] [Fintype B]
    (X Y : A → B → ℝ) :
    nativeNormalizedMatrix (X-Y) = nativeNormalizedMatrix X - nativeNormalizedMatrix Y := by
  change _ • (matrixEuclidean X - matrixEuclidean Y) = _
  rw [smul_sub]
  rfl

section FieldMap
variable {M O : Type*} {I₀ : Type u} {I : M → Type u} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [Fintype I₀]
    [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]

noncomputable def nativeGaussianFieldEntry
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) (i₀ : I₀) (a : O) :
    ContinuousMultilinearMap ℝ (fun m => EuclideanSpace ℝ (I m × P m)) ℝ :=
  ∑ i : (m : M) → I m, ∑ p : (m : M) → P m,
    ((Real.sqrt ν)⁻¹ * C a p * G (i₀,i)) •
      (ContinuousMultilinearMap.mkPiAlgebra ℝ M ℝ).compContinuousLinearMap
        (fun m => EuclideanSpace.proj (i m,p m))

noncomputable def nativeGaussianFieldMultilinear
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) :
    ContinuousMultilinearMap ℝ (fun m => EuclideanSpace ℝ (I m × P m))
      (EuclideanSpace ℝ (I₀ × O)) := by
  classical
  exact ∑ ia : I₀ × O, (nativeGaussianFieldEntry C ν G ia.1 ia.2).smulRight
    (EuclideanSpace.single ia 1)

omit [Fintype O] [Fintype I₀] in
theorem nativeGaussianFieldEntry_apply
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ)
    (X : (m : M) → EuclideanSpace ℝ (I m × P m)) (i₀ : I₀) (a : O) :
    nativeGaussianFieldEntry C ν G i₀ a X =
      nativeGaussianField C ν (fun m i p => X m (i,p)) G i₀ a := by
  simp only [nativeGaussianFieldEntry, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, nativeGaussianField,
    nativeCoreFeature, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  change ((Real.sqrt ν)⁻¹*C a p*G (i₀,i)) * (∏ m, X m (i m,p m)) =
    (Real.sqrt ν)⁻¹ * ((C a p * ∏ m, X m (i m,p m)) * G (i₀,i))
  ring

theorem nativeGaussianFieldMultilinear_apply
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ)
    (X : (m : M) → EuclideanSpace ℝ (I m × P m)) :
    nativeGaussianFieldMultilinear C ν G X =
      matrixEuclidean (nativeGaussianField C ν (fun m i p => X m (i,p)) G) := by
  classical
  ext ia
  rcases ia with ⟨i,a⟩
  change (EuclideanSpace.proj (i,a)) (nativeGaussianFieldMultilinear C ν G X) = _
  simp [nativeGaussianFieldMultilinear, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply, map_sum, EuclideanSpace.single_apply,
    mul_ite, nativeGaussianFieldEntry_apply, matrixEuclidean]

attribute [local irreducible] nativeGaussianFieldMultilinear

theorem nativeGaussianFieldMultilinear_norm_bound
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) :
    ‖nativeGaussianFieldMultilinear C ν G‖ ≤
      (Real.sqrt ν)⁻¹ * nativeCoreL1 C * ‖nativeTensorForm G‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (by positivity) (nativeCoreL1_nonneg C)) (norm_nonneg _))
  intro X
  rw [nativeGaussianFieldMultilinear_apply]
  have h := nativeGaussianField_norm_bound C ν (fun m i p => X m (i,p)) G
  have he (m : M) : matrixEuclidean (fun i p => X m (i,p)) = X m := by
    ext ip
    rfl
  simpa only [he] using h

noncomputable def nativeNormalizedFieldMultilinear
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) :
    ContinuousMultilinearMap ℝ (fun m => EuclideanSpace ℝ (I m × P m))
      (EuclideanSpace ℝ (I₀ × O)) :=
  ((Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ *
    ∏ m, Real.sqrt (Fintype.card (I m) : ℝ)) • nativeGaussianFieldMultilinear C ν G

theorem nativeNormalizedFieldMultilinear_apply [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ)
    (X : (m : M) → I m → P m → ℝ) :
    nativeNormalizedFieldMultilinear C ν G (fun m => nativeNormalizedMatrix (X m)) =
      nativeNormalizedMatrix (nativeGaussianField C ν X G) := by
  unfold nativeNormalizedFieldMultilinear
  simp only [ContinuousMultilinearMap.smul_apply, nativeNormalizedMatrix,
    ContinuousMultilinearMap.map_smul_univ, smul_smul]
  have hc : (∏ m, Real.sqrt (Fintype.card (I m) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun m _ => (Real.sqrt_pos.2
      (by exact_mod_cast Fintype.card_pos (α := I m))).ne')
  have hs : ((Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ *
      ∏ m, Real.sqrt (Fintype.card (I m) : ℝ)) *
      (∏ m, (Real.sqrt (Fintype.card (I m) : ℝ))⁻¹) =
      (Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib]
    rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hs' : (∏ m, (Real.sqrt (Fintype.card (I m) : ℝ))⁻¹) *
      ((Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ * ∏ m, Real.sqrt (Fintype.card (I m) : ℝ)) =
      (Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ := by rw [mul_comm]; exact hs
  rw [hs', nativeGaussianFieldMultilinear_apply]
  rfl

theorem nativeNormalizedFieldMultilinear_norm_bound
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) :
    ‖nativeNormalizedFieldMultilinear C ν G‖ ≤
      nativeFieldDimensionScale (I₀ := I₀) (I := I) ν *
        nativeCoreL1 C * ‖nativeTensorForm G‖ := by
  unfold nativeNormalizedFieldMultilinear
  have hs := norm_smul
    ((Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ * ∏ m, Real.sqrt (Fintype.card (I m) : ℝ))
    (nativeGaussianFieldMultilinear C ν G)
  rw [hs, Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left (nativeGaussianFieldMultilinear_norm_bound C ν G)
    (show 0 ≤ (Real.sqrt (Fintype.card I₀ : ℝ))⁻¹ *
      ∏ m, Real.sqrt (Fintype.card (I m) : ℝ) by positivity)
  convert h using 1
  unfold nativeFieldDimensionScale
  ring

theorem nativeGaussianField_difference_bound [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ)
    (X Y : (m : M) → I m → P m → ℝ) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hX : ∀ m, normalizedFrobenius (X m) ≤ R)
    (hY : ∀ m, normalizedFrobenius (Y m) ≤ R)
    (hXY : ∀ m, normalizedFrobenius (X m-Y m) ≤ δ) :
    normalizedFrobenius (nativeGaussianField C ν X G - nativeGaussianField C ν Y G) ≤
      (nativeFieldDimensionScale (I₀ := I₀) (I := I) ν * nativeCoreL1 C *
        ‖nativeTensorForm G‖) * Fintype.card M * R ^ (Fintype.card M-1) * δ := by
  let f := nativeNormalizedFieldMultilinear C ν G
  let x := fun m => nativeNormalizedMatrix (X m)
  let y := fun m => nativeNormalizedMatrix (Y m)
  have hx : ‖x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).2
    (fun m => (nativeNormalizedMatrix_norm (X m)).trans_le (hX m))
  have hy : ‖y‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).2
    (fun m => (nativeNormalizedMatrix_norm (Y m)).trans_le (hY m))
  have hxy : ‖x-y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 (fun m => by
    change ‖nativeNormalizedMatrix (X m)-nativeNormalizedMatrix (Y m)‖ ≤ δ
    rw [← nativeNormalizedMatrix_sub, nativeNormalizedMatrix_norm]
    exact hXY m)
  have he : ‖f x-f y‖ =
      normalizedFrobenius (nativeGaussianField C ν X G - nativeGaussianField C ν Y G) := by
    dsimp only [f,x,y]
    rw [nativeNormalizedFieldMultilinear_apply, nativeNormalizedFieldMultilinear_apply,
      ← nativeNormalizedMatrix_sub, nativeNormalizedMatrix_norm]
  rw [← he]
  calc
    _ ≤ ‖f‖ * Fintype.card M * max ‖x‖ ‖y‖ ^ (Fintype.card M-1) * ‖x-y‖ :=
      f.norm_image_sub_le x y
    _ ≤ (nativeFieldDimensionScale (I₀ := I₀) (I := I) ν * nativeCoreL1 C *
        ‖nativeTensorForm G‖) * Fintype.card M * R ^ (Fintype.card M-1) * δ := by
      have hb := nativeNormalizedFieldMultilinear_norm_bound C ν G
      have hc := nativeCoreL1_nonneg C
      have hd := nativeFieldDimensionScale_nonneg (I₀ := I₀) (I := I) ν
      gcongr
      exact max_le hx hy

theorem nativeGaussianField_difference_uniform [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ)
    (X Y : (m : M) → I m → P m → ℝ) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hX : ∀ m, normalizedFrobenius (X m) ≤ R)
    (hY : ∀ m, normalizedFrobenius (Y m) ≤ R)
    (hXY : ∀ m, normalizedFrobenius (X m-Y m) ≤ δ)
    (hG : ‖nativeTensorForm G‖ ≤ rectangularGaussianThreshold (Fintype.card M + 1) 1 *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) :
    normalizedFrobenius (nativeGaussianField C ν X G - nativeGaussianField C ν Y G) ≤
      nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν *
        Fintype.card M * R ^ (Fintype.card M-1) * δ := by
  apply (nativeGaussianField_difference_bound C ν G X Y R δ hR hδ hX hY hXY).trans
  have hc : nativeFieldDimensionScale (I₀ := I₀) (I := I) ν * nativeCoreL1 C *
      ‖nativeTensorForm G‖ ≤ nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν := by
    have h := mul_le_mul_of_nonneg_left hG
      (mul_nonneg (nativeFieldDimensionScale_nonneg (I₀ := I₀) (I := I) ν)
        (nativeCoreL1_nonneg C))
    convert h using 1
    unfold nativeGaussianFieldThreshold
    ring
  gcongr

end FieldMap
end AmpLean
