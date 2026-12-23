import AmpLean.NativeAMPRecursion
import AmpLean.NativeUniformField

/-! One-step joint bounds for actual empirical coefficients and iterates.
Only row-map regularity, previous path bounds and a uniform tensor-field
bound are inputs; no boundedness of empirical coefficients is presumed. -/

namespace AmpLean
set_option maxHeartbeats 2600000

section Bounds
variable {S : Type*} {P I : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

def NativeAMPStateBound (z : NativeAMPState I P) (R : ℝ) : Prop :=
  ∀ n, normalizedFrobenius (z.previous n) ≤ R ∧
    normalizedFrobenius (z.current n) ≤ R ∧
    normalizedFrobenius (z.previousField n) ≤ R ∧
    ‖(z.previousCovariance n).val‖ ≤ R

omit [Fintype S] [DecidableEq S] [∀ n, DecidableEq (P n)] [∀ n, Nonempty (I n)] in
theorem NativeAMPStateBound.mono {z : NativeAMPState I P} {R R' : ℝ}
    (h : NativeAMPStateBound z R) (hR : R ≤ R') : NativeAMPStateBound z R' :=
  fun n => ⟨(h n).1.trans hR, (h n).2.1.trans hR,
    (h n).2.2.1.trans hR, (h n).2.2.2.trans hR⟩

noncomputable def nativeCovarianceRadius
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (n : S) : ℝ :=
  a * ‖coreCovarianceMap (nativeModeCore C n) 1‖ *
    ∏ _m : {m : S // m ≠ n}, R*R

noncomputable def nativeReactionRadius
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L : S → ℝ) (n : S) : ℝ :=
  a * ‖coreCovarianceMap (nativeModeCore C n) 1‖ *
    ∑ m : {m : S // m ≠ n}, (Real.sqrt (Fintype.card (P m) : ℝ)*L m) *
      ∏ _k ∈ (Finset.univ : Finset {m : S // m ≠ n}).erase m, R*R

noncomputable def nativeFieldRadius
    (C : ((n : S) → P n) → ℝ) (a R Z : ℝ) (L : S → ℝ) (n : S) : ℝ :=
  R*nativeCovarianceRadius C a R n +
    Z*R^Fintype.card {m : S // m ≠ n} + R*nativeReactionRadius C a R L n

omit [∀ n, DecidableEq (P n)] in
theorem nativeCovarianceRadius_nonneg
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (ha : 0 ≤ a) (n : S) :
    0 ≤ nativeCovarianceRadius C a R n := by
  unfold nativeCovarianceRadius
  exact mul_nonneg (mul_nonneg ha (norm_nonneg _))
    (Finset.prod_nonneg (fun _ _ => mul_self_nonneg R))

omit [∀ n, DecidableEq (P n)] in
theorem nativeReactionRadius_nonneg
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L : S → ℝ)
    (ha : 0 ≤ a) (hL : ∀ n, 0 ≤ L n) (n : S) :
    0 ≤ nativeReactionRadius C a R L n := by
  unfold nativeReactionRadius
  apply mul_nonneg (mul_nonneg ha (norm_nonneg _))
  exact Finset.sum_nonneg (fun m _ => mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (hL m))
    (Finset.prod_nonneg (fun _ _ => mul_self_nonneg R)))

omit [∀ n, DecidableEq (P n)] in
theorem nativeFieldRadius_nonneg
    (C : ((n : S) → P n) → ℝ) (a R Z : ℝ) (L : S → ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hL : ∀ n, 0 ≤ L n) (n : S) :
    0 ≤ nativeFieldRadius C a R Z L n := by
  unfold nativeFieldRadius
  exact add_nonneg (add_nonneg
    (mul_nonneg hR (nativeCovarianceRadius_nonneg C a R ha n))
    (mul_nonneg hZ (pow_nonneg hR _)))
    (mul_nonneg hR (nativeReactionRadius_nonneg C a R L ha hL n))

omit [∀ n, DecidableEq (P n)] [∀ n, Nonempty (I n)] in
theorem nativeModeCovarianceMap_ball_bound
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (a R : ℝ)
    (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R)
    (X Y : NativeArrays I P)
    (hX : ∀ n, normalizedFrobenius (X n) ≤ R)
    (hY : ∀ n, normalizedFrobenius (Y n) ≤ R) (n : S) :
    ‖nativeModeCovarianceMap C α n (fun m => nativeOverlap (X m) (Y m))‖ ≤
      nativeCovarianceRadius C a R n := by
  have ha : 0 ≤ a := (abs_nonneg (α n)).trans (hα n)
  apply (nativeModeCovarianceMap_norm_bound C α n X Y).trans
  unfold nativeCovarianceRadius
  apply mul_le_mul
    (mul_le_mul_of_nonneg_right (hα n) (norm_nonneg _)) ?_
    (Finset.prod_nonneg (fun m _ => mul_nonneg
      (normalizedFrobenius_nonneg _) (normalizedFrobenius_nonneg _)))
    (mul_nonneg ha (norm_nonneg _))
  exact Finset.prod_le_prod (fun m _ => mul_nonneg
    (normalizedFrobenius_nonneg _) (normalizedFrobenius_nonneg _))
    (fun m _ => mul_le_mul (hX m) (hY m) (normalizedFrobenius_nonneg _) hR)

omit [Fintype S] [DecidableEq S] in
theorem nativeAMPJacobian_bound
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (t : ℕ) (z : NativeAMPState I P) (R : ℝ) (L : S → ℝ)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hz : NativeAMPStateBound z R) (n : S) :
    ‖nativeAMPJacobian f t z n‖ ≤ Real.sqrt (Fintype.card (P n) : ℝ)*L n := by
  unfold nativeAMPJacobian
  split_ifs
  · simpa only [norm_zero] using mul_nonneg (Real.sqrt_nonneg _) (hf n).constant_nonneg
  · exact nativeAverageJacobian_bound (hf n) _ _ (hz n).2.2.2

theorem nativeAMPReaction_bound
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (a R : ℝ)
    (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (t : ℕ) (z : NativeAMPState I P) (L : S → ℝ)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hz : NativeAMPStateBound z R) (n : S) :
    ‖nativeAMPReaction C α f t z n‖ ≤ nativeReactionRadius C a R L n := by
  have ha : 0 ≤ a := (abs_nonneg (α n)).trans (hα n)
  have hq (m : S) : ‖nativeOverlap (z.previous m) (z.current m)‖ ≤ R*R :=
    (nativeOverlap_norm_bound _ _).trans (mul_le_mul (hz m).1 (hz m).2.1
      (normalizedFrobenius_nonneg _) hR)
  change ‖coreReactionMap (nativeModeCore C n) (α n) _ _‖ ≤ _
  apply (coreReactionMap_growth _ _ _ _).trans
  unfold nativeReactionRadius
  apply mul_le_mul
    (mul_le_mul_of_nonneg_right (hα n) (norm_nonneg _)) ?_
    (Finset.sum_nonneg (fun m _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))))
    (mul_nonneg ha (norm_nonneg _))
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul (nativeAMPJacobian_bound f t z R L hf hz m) ?_
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (hf m).constant_nonneg)
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => hq k)

theorem nativeAMPField_bound
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (a R Z : ℝ)
    (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) (L : S → ℝ)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hz : NativeAMPStateBound z R)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hH : ∀ n, normalizedFrobenius (H z.current n) ≤ Z*R^Fintype.card {m : S // m ≠ n})
    (n : S) :
    normalizedFrobenius (nativeAMPField C α f A H t z n) ≤
      nativeFieldRadius C a R Z L n := by
  have hs := normalizedFrobenius_right_multiply (A n)
    (nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (z.current m)))
  have hs' : normalizedFrobenius (nativeRightMultiply (A n)
      (nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (z.current m)))) ≤
      R*nativeCovarianceRadius C a R n :=
    hs.trans (mul_le_mul (hA n)
      (nativeModeCovarianceMap_ball_bound C α a R hα hR A z.current hA (fun m => (hz m).2.1) n)
      (norm_nonneg _) hR)
  have ho : normalizedFrobenius
      (nativeRightMultiply (z.previous n) (nativeAMPReaction C α f t z n)) ≤
      R*nativeReactionRadius C a R L n :=
    (normalizedFrobenius_right_multiply _ _).trans
      (mul_le_mul (hz n).1 (nativeAMPReaction_bound C α a R hα hR f t z L hf hz n)
        (norm_nonneg _) hR)
  unfold nativeAMPField
  rw [sub_eq_add_neg]
  apply (normalizedFrobenius_triangle _ _).trans
  rw [normalizedFrobenius_neg]
  exact add_le_add ((normalizedFrobenius_triangle _ _).trans (add_le_add hs' (hH n))) ho

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian

theorem nativeAMPStep_joint_bound
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (a R Z : ℝ) (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) (L Lnext : S → ℝ)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hnext : ∀ n, NativeRowMapBounds (f n t) (nativeCovarianceRadius C a R n) (Lnext n))
    (hz : NativeAMPStateBound z R)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hH : ∀ n, normalizedFrobenius (H z.current n) ≤ Z*R^Fintype.card {m : S // m ≠ n})
    (n : S) :
    let z' := nativeAMPStep C α hα0 f A H t z
    ‖(z'.previousCovariance n).val‖ ≤ nativeCovarianceRadius C a R n ∧
    ‖nativeAMPJacobian f t z n‖ ≤ Real.sqrt (Fintype.card (P n) : ℝ)*L n ∧
    ‖nativeAMPReaction C α f t z n‖ ≤ nativeReactionRadius C a R L n ∧
    normalizedFrobenius (z'.previousField n) ≤ nativeFieldRadius C a R Z L n ∧
    normalizedFrobenius (z'.current n) ≤
      2*Lnext n*(1+nativeFieldRadius C a R Z L n) := by
  have hK := nativeModeCovarianceMap_ball_bound C α a R hα hR z.current z.current
    (fun m => (hz m).2.1) (fun m => (hz m).2.1) n
  have hB := nativeAMPField_bound C α a R Z hα hR f A H t z L hf hz hA hH n
  refine ⟨hK, nativeAMPJacobian_bound f t z R L hf hz n,
    nativeAMPReaction_bound C α a R hα hR f t z L hf hz n, hB, ?_⟩
  apply (nativeDenoiseArray_growth (hnext n)
    (nativeAMPField C α f A H t z n)
    (nativeEmpiricalCovariance C α hα0 z.current n) hK).trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left hB 1)
    (mul_nonneg (by norm_num) (hnext n).constant_nonneg)

end Bounds
end AmpLean
