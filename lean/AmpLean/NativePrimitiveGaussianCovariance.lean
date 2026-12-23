import AmpLean.NativeCoreCoordinates
import AmpLean.NativeHistoryCovariance

/-! Joint primitive scalar covariance from the native iterate Grams.
Selector cores prove PSD even with repeated answers and singular Grams.
Core-weighting recovers the native residual covariance entry by entry. -/

namespace AmpLean
set_option maxHeartbeats 2400000
section PrimitiveCovariance
variable {M T : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype T]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    (α : M → ℝ) (Q : (m : M) → Matrix (T × P m) (T × P m) ℝ)

noncomputable def nativePrimitiveGaussianCovariance (n : M) :
    Matrix (T × ((m : M) → P m)) (T × ((m : M) → P m)) ℝ :=
  fun sp tq => α n * ∏ m : {m : M // m ≠ n}, Q m (sp.1,sp.2 m) (tq.1,tq.2 m)

noncomputable def nativePrimitiveSelectorCore (n : M) (r : (m : M) → P m)
    (q : (m : {m : M // m ≠ n}) → P m) : ℝ :=
  if q = (fun m : {m : M // m ≠ n} => r m.val) then 1 else 0

omit [Fintype T] in
theorem nativePrimitiveGaussianCovariance_selector (n : M) :
    nativePrimitiveGaussianCovariance α Q n =
      nativeHistoryCovariance (nativePrimitiveSelectorCore (P := P) n) (α n)
        (fun m : {m : M // m ≠ n} => Q m) := by
  classical
  ext sp tq
  rw [nativeHistoryCovariance,coreCovarianceMap_apply]
  simp [nativePrimitiveGaussianCovariance,nativePrimitiveSelectorCore,
    matrixEuclidean,ite_mul]

theorem nativePrimitiveGaussianCovariance_posSemidef (n : M) (hα : 0 ≤ α n)
    (hQ : ∀ m, (Q m).PosSemidef) :
    (nativePrimitiveGaussianCovariance α Q n).PosSemidef := by
  rw [nativePrimitiveGaussianCovariance_selector α Q n]
  exact nativeHistoryCovariance_posSemidef _ _ hα
    (fun m : {m : M // m ≠ n} => Q m) (fun m => hQ m)

omit [Fintype T] [∀ m, DecidableEq (P m)] in
theorem nativePrimitiveGaussianCovariance_core_weighted
    (C : ((m : M) → P m) → ℝ) (n : M) (s t : T) (a b : P n) :
    (∑ r : (m : {m : M // m ≠ n}) → P m,
      ∑ q : (m : {m : M // m ≠ n}) → P m,
        C ((Equiv.piSplitAt n P).symm (a,r)) *
          C ((Equiv.piSplitAt n P).symm (b,q)) *
          nativePrimitiveGaussianCovariance α Q n
            (s,(Equiv.piSplitAt n P).symm (a,r))
            (t,(Equiv.piSplitAt n P).symm (b,q))) =
      nativeHistoryCovariance (nativeModeCore C n) (α n)
        (fun m : {m : M // m ≠ n} => Q m) (s,a) (t,b) := by
  classical
  rw [nativeHistoryCovariance,coreCovarianceMap_apply]
  simp only [nativePrimitiveGaussianCovariance,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  have hp :
      (∏ m : {m : M // m ≠ n},
        Q m (s,(Equiv.piSplitAt n P).symm (a,r) m)
          (t,(Equiv.piSplitAt n P).symm (b,q) m)) =
      ∏ m : {m : M // m ≠ n}, Q m (s,r m) (t,q m) := by
    apply Finset.prod_congr rfl
    intro m _
    simp [Equiv.piSplitAt,m.property]
  rw [hp]
  simp only [nativeModeCore,matrixEuclidean,WithLp.equiv_symm_pi_apply]
  ring

end PrimitiveCovariance
end AmpLean
