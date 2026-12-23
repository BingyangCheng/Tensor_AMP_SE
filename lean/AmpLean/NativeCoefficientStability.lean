import AmpLean.NativeStateError

/-! Local differences of the empirical coefficients, with the Jacobian
computed from the saved field and covariance. All constants below depend
on the fixed core/channel sets and scalar bounds, not on row counts. -/

namespace AmpLean
set_option maxHeartbeats 2600000

section Constants
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]

noncomputable def nativeCoreLipschitz
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (n : S) : ℝ :=
  a * ‖coreCovarianceMap (nativeModeCore C n) 1‖ *
    Fintype.card {m : S // m ≠ n} * (R*R)^(Fintype.card {m : S // m ≠ n}-1)

noncomputable def nativeJacobianEnvelope (L : S → ℝ) : ℝ :=
  ∑ n, Real.sqrt (Fintype.card (P n) : ℝ)*L n

noncomputable def nativeReactionLipschitz
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L : S → ℝ) (n : S) : ℝ :=
  (Fintype.card {m : S // m ≠ n} : ℝ) *
    (a * ‖coreCovarianceMap (nativeModeCore C n) 1‖ *
      Fintype.card {m : S // m ≠ n} *
      (R*R+nativeJacobianEnvelope (P := P) L)^(Fintype.card {m : S // m ≠ n}-1)) *
    (2*R+2*nativeJacobianEnvelope (P := P) L)

theorem nativeCoreLipschitz_nonneg
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (ha : 0 ≤ a) (n : S) :
    0 ≤ nativeCoreLipschitz C a R n := by
  unfold nativeCoreLipschitz
  exact mul_nonneg (mul_nonneg (mul_nonneg ha (norm_nonneg _)) (Nat.cast_nonneg _))
    (pow_nonneg (mul_self_nonneg R) _)

omit [DecidableEq S] in
theorem nativeJacobianEnvelope_nonneg (L : S → ℝ) (hL : ∀ n, 0 ≤ L n) :
    0 ≤ nativeJacobianEnvelope (P := P) L :=
  Finset.sum_nonneg (fun n _ => mul_nonneg (Real.sqrt_nonneg _) (hL n))

omit [DecidableEq S] in
theorem nativeJacobianEnvelope_le (L : S → ℝ) (hL : ∀ n, 0 ≤ L n) (n : S) :
    Real.sqrt (Fintype.card (P n) : ℝ)*L n ≤ nativeJacobianEnvelope (P := P) L :=
  Finset.single_le_sum (fun m _ => mul_nonneg (Real.sqrt_nonneg _) (hL m))
    (f := fun m => Real.sqrt (Fintype.card (P m) : ℝ)*L m) (Finset.mem_univ n)

theorem nativeReactionLipschitz_nonneg
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L : S → ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hL : ∀ n, 0 ≤ L n) (n : S) :
    0 ≤ nativeReactionLipschitz C a R L n := by
  have hj := nativeJacobianEnvelope_nonneg (P := P) L hL
  unfold nativeReactionLipschitz
  positivity

end Constants

theorem nativeOverlap_ball_difference {I P Q : Type*}
    [Fintype I] [Fintype P] [Fintype Q]
    (X X' : I → P → ℝ) (Y Y' : I → Q → ℝ) (R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hX' : normalizedFrobenius X' ≤ R) (hY : normalizedFrobenius Y ≤ R)
    (hXX' : normalizedFrobenius (X-X') ≤ δ)
    (hYY' : normalizedFrobenius (Y-Y') ≤ δ) :
    ‖nativeOverlap X Y-nativeOverlap X' Y'‖ ≤ 2*R*δ := by
  apply (nativeOverlap_difference_bound X X' Y Y').trans
  calc
    _ ≤ δ*R+R*δ := add_le_add
      (mul_le_mul hXX' hY (normalizedFrobenius_nonneg _) hδ)
      (mul_le_mul hX' hYY' (normalizedFrobenius_nonneg _) hR)
    _ = _ := by ring

section State
variable {S : Type*} {I P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

omit [∀ n, DecidableEq (P n)] [∀ n, Nonempty (I n)] in
theorem nativeModeCovarianceMap_ball_difference
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (a R δ : ℝ)
    (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (X X' Y Y' : NativeArrays I P)
    (hX : ∀ n, normalizedFrobenius (X n) ≤ R)
    (hX' : ∀ n, normalizedFrobenius (X' n) ≤ R)
    (hY : ∀ n, normalizedFrobenius (Y n) ≤ R)
    (hY' : ∀ n, normalizedFrobenius (Y' n) ≤ R)
    (hXX' : ∀ n, normalizedFrobenius (X n-X' n) ≤ δ)
    (hYY' : ∀ n, normalizedFrobenius (Y n-Y' n) ≤ δ) (n : S) :
    ‖nativeModeCovarianceMap C α n (fun m => nativeOverlap (X m) (Y m))-
      nativeModeCovarianceMap C α n (fun m => nativeOverlap (X' m) (Y' m))‖ ≤
      (nativeCoreLipschitz C a R n * (2*R))*δ := by
  have ha : 0 ≤ a := (abs_nonneg (α n)).trans (hα n)
  have hb (U V : NativeArrays I P)
      (hU : ∀ m, normalizedFrobenius (U m) ≤ R)
      (hV : ∀ m, normalizedFrobenius (V m) ≤ R) (m : S) :
      ‖nativeOverlap (U m) (V m)‖ ≤ R*R :=
    (nativeOverlap_norm_bound _ _).trans
      (mul_le_mul (hU m) (hV m) (normalizedFrobenius_nonneg _) hR)
  have hd : ‖(fun m : {m : S // m ≠ n} => nativeOverlap (X m) (Y m))-
      (fun m : {m : S // m ≠ n} => nativeOverlap (X' m) (Y' m))‖ ≤ 2*R*δ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro m
    exact nativeOverlap_ball_difference _ _ _ _ R δ hR hδ (hX' m) (hY m)
      (hXX' m) (hYY' m)
  have h := coreCovarianceMap_local_bound (nativeModeCore C n) (α n) a (R*R)
    (hα n) (mul_self_nonneg R) _ _ (fun m => hb X Y hX hY m)
    (fun m => hb X' Y' hX' hY' m)
  change ‖coreCovarianceMap _ _ _-coreCovarianceMap _ _ _‖ ≤ _
  apply h.trans
  change nativeCoreLipschitz C a R n * _ ≤ _
  calc
    _ ≤ nativeCoreLipschitz C a R n * (2*R*δ) :=
      mul_le_mul_of_nonneg_left hd (nativeCoreLipschitz_nonneg C a R ha n)
    _ = _ := by ring

omit [Fintype S] [DecidableEq S] in
theorem nativeAMPJacobian_difference
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (t : ℕ) (z w : NativeAMPState I P) (R δ : ℝ) (L : S → ℝ)
    (hδ : 0 ≤ δ) (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hz : NativeAMPStateBound z R) (hw : NativeAMPStateBound w R)
    (hzw : NativeAMPStateError z w δ) (n : S) :
    ‖nativeAMPJacobian f t z n-nativeAMPJacobian f t w n‖ ≤
      (2*(Real.sqrt (Fintype.card (P n) : ℝ)*L n))*δ := by
  unfold nativeAMPJacobian
  split_ifs
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) (hf n).constant_nonneg)) hδ
  · apply (nativeAverageJacobian_difference (hf n)
      (z.previousField n) (w.previousField n)
      (z.previousCovariance n) (w.previousCovariance n) (hz n).2.2.2 (hw n).2.2.2).trans
    calc
      _ ≤ (Real.sqrt (Fintype.card (P n) : ℝ)*L n)*(δ+δ) :=
        mul_le_mul_of_nonneg_left (add_le_add (hzw n).2.2.1 (hzw n).2.2.2)
          (mul_nonneg (Real.sqrt_nonneg _) (hf n).constant_nonneg)
      _ = _ := by ring

theorem nativeAMPReaction_difference
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (a R δ : ℝ)
    (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (t : ℕ) (z w : NativeAMPState I P) (L : S → ℝ)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hz : NativeAMPStateBound z R) (hw : NativeAMPStateBound w R)
    (hzw : NativeAMPStateError z w δ) (n : S) :
    ‖nativeAMPReaction C α f t z n-nativeAMPReaction C α f t w n‖ ≤
      nativeReactionLipschitz C a R L n*δ := by
  have hL : ∀ m, 0 ≤ L m := fun m => (hf m).constant_nonneg
  let J := nativeJacobianEnvelope (P := P) L
  have hJ : 0 ≤ J := nativeJacobianEnvelope_nonneg L hL
  have hq (v : NativeAMPState I P) (hv : NativeAMPStateBound v R) (m : S) :
      ‖nativeOverlap (v.previous m) (v.current m)‖ ≤ R*R+J :=
    ((nativeOverlap_norm_bound _ _).trans
      (mul_le_mul (hv m).1 (hv m).2.1 (normalizedFrobenius_nonneg _) hR)).trans
      (le_add_of_nonneg_right hJ)
  have hj (v : NativeAMPState I P) (hv : NativeAMPStateBound v R) (m : S) :
      ‖nativeAMPJacobian f t v m‖ ≤ R*R+J :=
    ((nativeAMPJacobian_bound f t v R L hf hv m).trans
      (nativeJacobianEnvelope_le L hL m)).trans (le_add_of_nonneg_left (mul_self_nonneg R))
  have hqdiff : ‖(fun m : {m : S // m ≠ n} => nativeOverlap (z.previous m) (z.current m))-
      (fun m : {m : S // m ≠ n} => nativeOverlap (w.previous m) (w.current m))‖ ≤
      2*R*δ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro m
    exact nativeOverlap_ball_difference _ _ _ _ R δ hR hδ (hw m).1 (hz m).2.1
      (hzw m).1 (hzw m).2.1
  have hjdiff : ‖(fun m : {m : S // m ≠ n} => nativeAMPJacobian f t z m)-
      (fun m : {m : S // m ≠ n} => nativeAMPJacobian f t w m)‖ ≤ 2*J*δ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro m
    apply (nativeAMPJacobian_difference f t z w R δ L hδ hf hz hw hzw m).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (nativeJacobianEnvelope_le L hL m) (by norm_num)) hδ
  have h := coreReactionMap_local_bound (nativeModeCore C n) (α n) a (R*R+J)
    (hα n) (add_nonneg (mul_self_nonneg R) hJ)
    _ _ _ _ (fun m => hq z hz m) (fun m => hj z hz m)
    (fun m => hq w hw m) (fun m => hj w hw m)
  change ‖coreReactionMap _ _ _ _-coreReactionMap _ _ _ _‖ ≤ _
  apply h.trans
  have ha : 0 ≤ a := (abs_nonneg (α n)).trans (hα n)
  calc
    _ ≤ (Fintype.card {m : S // m ≠ n} : ℝ) *
        (a * ‖coreCovarianceMap (nativeModeCore C n) 1‖ *
          Fintype.card {m : S // m ≠ n} * (R*R+J)^(Fintype.card {m : S // m ≠ n}-1)) *
        (2*R*δ+2*J*δ) := mul_le_mul_of_nonneg_left (add_le_add hqdiff hjdiff) (by positivity)
    _ = _ := by dsimp [nativeReactionLipschitz, J]; ring

end State
end AmpLean
