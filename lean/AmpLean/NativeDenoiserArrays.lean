import AmpLean.NativePSDRowMaps

/-! The PSD-domain row map and its actual derivative, lifted to empirical
arrays and average Jacobians in the normalized native row norm. -/

namespace AmpLean
set_option maxHeartbeats 2200000

theorem normalizedFrobenius_row_domination {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X : I → P → ℝ) (Y : I → Q → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ i, ‖nativeRow Y i‖ ≤ L*‖nativeRow X i‖) :
    normalizedFrobenius Y ≤ L*normalizedFrobenius X := by
  have hs : ‖matrixEuclidean Y‖^2 ≤ L^2*‖matrixEuclidean X‖^2 := by
    rw [matrixEuclidean_row_energy, matrixEuclidean_row_energy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr (hrow i)
  have hn : ‖matrixEuclidean Y‖ ≤ L*‖matrixEuclidean X‖ := by
    nlinarith [norm_nonneg (matrixEuclidean Y), norm_nonneg (matrixEuclidean X),
      mul_nonneg hL (norm_nonneg (matrixEuclidean X))]
  dsimp only [normalizedFrobenius]
  have h := mul_le_mul_of_nonneg_left hn
    (inv_nonneg.mpr (Real.sqrt_nonneg (Fintype.card I : ℝ)))
  convert h using 1
  ring

noncomputable def nativeDenoiseArray {I P : Type*} [Fintype P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (B : I → P → ℝ) (S : NativeCovariance P) : I → P → ℝ :=
  fun i a => f (nativeRow B i) S a

theorem nativeDenoiseArray_row {I P : Type*} [Fintype P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (B : I → P → ℝ) (S : NativeCovariance P) (i : I) :
    nativeRow (nativeDenoiseArray f B S) i = f (nativeRow B i) S := by
  ext a
  rfl

theorem nativeDenoiseArray_growth {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (B : I → P → ℝ) (S : NativeCovariance P) (hS : ‖S.val‖ ≤ R) :
    normalizedFrobenius (nativeDenoiseArray f B S) ≤
      2*L*(1+normalizedFrobenius B) := by
  apply normalizedFrobenius_row_growth B _ L h.constant_nonneg
  intro i
  rw [nativeDenoiseArray_row]
  exact h.growth _ _ hS

theorem nativeDenoiseArray_field_difference {I P : Type*}
    [Fintype I] [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (B D : I → P → ℝ) (S : NativeCovariance P) (hS : ‖S.val‖ ≤ R) :
    normalizedFrobenius (nativeDenoiseArray f B S-nativeDenoiseArray f D S) ≤
      L*normalizedFrobenius (B-D) := by
  apply normalizedFrobenius_row_domination (B-D) _ L h.constant_nonneg
  intro i
  change ‖f (nativeRow B i) S-f (nativeRow D i) S‖ ≤
    L*‖nativeRow B i-nativeRow D i‖
  exact h.field_bound _ _ _ hS

theorem nativeDenoiseArray_covariance_difference {I P : Type*}
    [Fintype I] [Nonempty I] [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (B : I → P → ℝ) (S T : NativeCovariance P)
    (hS : ‖S.val‖ ≤ R) (hT : ‖T.val‖ ≤ R) :
    normalizedFrobenius (nativeDenoiseArray f B S-nativeDenoiseArray f B T) ≤
      2*L*‖S.val-T.val‖*(1+normalizedFrobenius B) := by
  have hrow : ∀ i, ‖nativeRow
      (nativeDenoiseArray f B S-nativeDenoiseArray f B T) i‖ ≤
      (L*‖S.val-T.val‖)*(1+‖nativeRow B i‖) := by
    intro i
    have hr := h.row_bound (nativeRow B i) (nativeRow B i) S T hS hT
    change ‖f (nativeRow B i) S-f (nativeRow B i) T‖ ≤ _
    simpa only [sub_self, norm_zero, mul_zero, zero_add, mul_right_comm] using hr
  have hb := normalizedFrobenius_row_growth B _ (L*‖S.val-T.val‖)
    (mul_nonneg h.constant_nonneg (norm_nonneg _)) hrow
  convert hb using 1
  ring

theorem nativeDenoiseArray_difference {I P : Type*}
    [Fintype I] [Nonempty I] [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (B D : I → P → ℝ) (S T : NativeCovariance P)
    (hS : ‖S.val‖ ≤ R) (hT : ‖T.val‖ ≤ R) :
    normalizedFrobenius (nativeDenoiseArray f B S-nativeDenoiseArray f D T) ≤
      L*normalizedFrobenius (B-D) +
        2*L*‖S.val-T.val‖*(1+normalizedFrobenius D) := by
  have he : nativeDenoiseArray f B S-nativeDenoiseArray f D T =
      (nativeDenoiseArray f B S-nativeDenoiseArray f D S) +
      (nativeDenoiseArray f D S-nativeDenoiseArray f D T) := by
    abel
  rw [he]
  exact (normalizedFrobenius_triangle _ _).trans (add_le_add
    (nativeDenoiseArray_field_difference h B D S hS)
    (nativeDenoiseArray_covariance_difference h D S T hS hT))

noncomputable def nativeAverageJacobian {I P : Type*}
    [Fintype I] [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (B : I → P → ℝ) (S : NativeCovariance P) : EuclideanSpace ℝ (P × P) :=
  nativeRowAverage (fun i ab => nativeFieldJacobian f (nativeRow B i) S ab)

theorem nativeAverageJacobian_apply {I P : Type*}
    [Fintype I] [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (B : I → P → ℝ) (S : NativeCovariance P) (a b : P) :
    nativeAverageJacobian f B S (a,b) = (Fintype.card I : ℝ)⁻¹ *
      ∑ i, (fderiv ℝ (fun z => f z S) (nativeRow B i) (EuclideanSpace.single a 1)) b := by
  rw [nativeAverageJacobian, nativeRowAverage_apply]
  rfl

theorem nativeAverageJacobian_bound {I P : Type*}
    [Fintype I] [Nonempty I] [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (B : I → P → ℝ) (S : NativeCovariance P) (hS : ‖S.val‖ ≤ R) :
    ‖nativeAverageJacobian f B S‖ ≤ Real.sqrt (Fintype.card P : ℝ)*L := by
  apply nativeRowAverage_uniform_bound
  intro i
  change ‖nativeFieldJacobian f (nativeRow B i) S‖ ≤ _
  exact h.jacobian_bound _ _ hS

theorem nativeAverageJacobian_difference {I P : Type*}
    [Fintype I] [Nonempty I] [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (B D : I → P → ℝ) (S T : NativeCovariance P)
    (hS : ‖S.val‖ ≤ R) (hT : ‖T.val‖ ≤ R) :
    ‖nativeAverageJacobian f B S-nativeAverageJacobian f D T‖ ≤
      (Real.sqrt (Fintype.card P : ℝ)*L) *
        (normalizedFrobenius (B-D)+‖S.val-T.val‖) := by
  let Y := fun i ab => nativeFieldJacobian f (nativeRow B i) S ab -
    nativeFieldJacobian f (nativeRow D i) T ab
  have he : nativeAverageJacobian f B S-nativeAverageJacobian f D T =
      nativeRowAverage Y := by
    unfold nativeAverageJacobian nativeRowAverage
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [he]
  apply nativeRowAverage_local_bound (B-D) Y (Real.sqrt (Fintype.card P : ℝ)*L)
    ‖S.val-T.val‖ (mul_nonneg (Real.sqrt_nonneg _) h.constant_nonneg)
  intro i
  change ‖nativeFieldJacobian f (nativeRow B i) S-nativeFieldJacobian f (nativeRow D i) T‖ ≤
    (Real.sqrt (Fintype.card P : ℝ)*L) *
      (‖nativeRow B i-nativeRow D i‖+‖S.val-T.val‖)
  exact h.jacobian_difference _ _ _ _ hS hT

end AmpLean

