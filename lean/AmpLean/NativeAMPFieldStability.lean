import AmpLean.NativeCoefficientStability
import AmpLean.NativeGaussianFieldStability
import AmpLean.NativeModeFieldEvent

/-! The empirical AMP field is locally stable on the same tensor event
used for path localization. Signal, Gaussian contraction and reaction
multiplier differences are controlled separately. -/

namespace AmpLean
set_option maxHeartbeats 2800000
universe u

section Field
variable {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

noncomputable def nativeEmpiricalFieldLipschitz
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L V : S → ℝ) (n : S) : ℝ :=
  R*(nativeCoreLipschitz C a R n*(2*R)) + V n +
    nativeReactionRadius C a R L n + R*nativeReactionLipschitz C a R L n

omit [∀ n, DecidableEq (P n)] in
theorem nativeEmpiricalFieldLipschitz_nonneg
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L V : S → ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hL : ∀ n, 0 ≤ L n) (hV : ∀ n, 0 ≤ V n) (n : S) :
    0 ≤ nativeEmpiricalFieldLipschitz C a R L V n := by
  unfold nativeEmpiricalFieldLipschitz
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hR (mul_nonneg (nativeCoreLipschitz_nonneg C a R ha n) (by positivity)))
    (hV n)) (nativeReactionRadius_nonneg C a R L ha hL n))
    (mul_nonneg hR (nativeReactionLipschitz_nonneg C a R L ha hR hL n))

omit [∀ n, DecidableEq (P n)] in
theorem nativeModeGaussianField_good_difference
    (C : ((n : S) → P n) → ℝ) (ν Z R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (G : ((n : S) → I n) → ℝ) (hG : NativeModeTensorGood G)
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z)
    (X Y : NativeArrays I P)
    (hX : ∀ n, normalizedFrobenius (X n) ≤ R)
    (hY : ∀ n, normalizedFrobenius (Y n) ≤ R)
    (hXY : ∀ n, normalizedFrobenius (X n-Y n) ≤ δ) (n : S) :
    normalizedFrobenius (nativeModeGaussianField C ν G X n-nativeModeGaussianField C ν G Y n) ≤
      (Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1))*δ := by
  apply (nativeGaussianField_difference_uniform (nativeModeCore C n) ν
    (fun i => G ((Equiv.piSplitAt n I).symm i))
    (fun m : {m : S // m ≠ n} => X m) (fun m : {m : S // m ≠ n} => Y m)
    R δ hR hδ (fun m => hX m) (fun m => hY m) (fun m => hXY m) (hG n)).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hscale n) (Nat.cast_nonneg _)) (pow_nonneg hR _)) hδ

theorem nativeAMPField_difference
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (a R δ : ℝ)
    (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z w : NativeAMPState I P) (L V : S → ℝ)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hz : NativeAMPStateBound z R) (hw : NativeAMPStateBound w R)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hzw : NativeAMPStateError z w δ)
    (hH : ∀ n, normalizedFrobenius (H z.current n-H w.current n) ≤ V n*δ) (n : S) :
    normalizedFrobenius (nativeAMPField C α f A H t z n-nativeAMPField C α f A H t w n) ≤
      nativeEmpiricalFieldLipschitz C a R L V n*δ := by
  let Θz := nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (z.current m))
  let Θw := nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (w.current m))
  have hmean : ‖Θz-Θw‖ ≤ (nativeCoreLipschitz C a R n*(2*R))*δ :=
    nativeModeCovarianceMap_ball_difference C α a R δ hα hR hδ A A z.current w.current
      hA hA (fun m => (hz m).2.1) (fun m => (hw m).2.1)
      (fun m => by simpa only [sub_self, normalizedFrobenius_zero] using hδ)
      (fun m => (hzw m).2.1) n
  have hsignal : normalizedFrobenius (nativeRightMultiply (A n) Θz-nativeRightMultiply (A n) Θw) ≤
      R*((nativeCoreLipschitz C a R n*(2*R))*δ) := by
    apply (normalizedFrobenius_right_difference (A n) (A n) Θz Θw).trans
    simp only [sub_self, normalizedFrobenius_zero, zero_mul, zero_add]
    exact mul_le_mul (hA n) hmean (norm_nonneg _) hR
  have hreaction : normalizedFrobenius
      (nativeRightMultiply (z.previous n) (nativeAMPReaction C α f t z n)-
        nativeRightMultiply (w.previous n) (nativeAMPReaction C α f t w n)) ≤
      δ*nativeReactionRadius C a R L n + R*(nativeReactionLipschitz C a R L n*δ) := by
    apply (normalizedFrobenius_right_difference _ _ _ _).trans
    exact add_le_add
      (mul_le_mul (hzw n).1 (nativeAMPReaction_bound C α a R hα hR f t z L hf hz n)
        (norm_nonneg _) hδ)
      (mul_le_mul (hw n).1 (nativeAMPReaction_difference C α a R δ hα hR hδ f t z w L hf hz hw hzw n)
        (norm_nonneg _) hR)
  have he : nativeAMPField C α f A H t z n-nativeAMPField C α f A H t w n =
      ((nativeRightMultiply (A n) Θz-nativeRightMultiply (A n) Θw)+
        (H z.current n-H w.current n)) -
        (nativeRightMultiply (z.previous n) (nativeAMPReaction C α f t z n)-
          nativeRightMultiply (w.previous n) (nativeAMPReaction C α f t w n)) := by
    dsimp only [nativeAMPField, Θz, Θw]
    abel
  rw [he, sub_eq_add_neg]
  apply (normalizedFrobenius_triangle _ _).trans
  rw [normalizedFrobenius_neg]
  apply (add_le_add ((normalizedFrobenius_triangle _ _).trans
    (add_le_add hsignal (hH n))) hreaction).trans
  exact le_of_eq (by unfold nativeEmpiricalFieldLipschitz; ring)

end Field
end AmpLean
