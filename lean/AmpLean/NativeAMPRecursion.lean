import AmpLean.NativeCoreCoordinates
import AmpLean.NativeDenoiserArrays
import AmpLean.NativeGaussianFieldBounds

/-! The empirical general-core AMP as an actual causal recursion.
The saved field and covariance are from the previous denoising step,
so the average Jacobian is evaluated at the correct time. -/

namespace AmpLean
set_option maxHeartbeats 2200000

section Recursion
variable {S : Type*} {I P : S → Type*}
    [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]

abbrev NativeArrays (I P : S → Type*) := (n : S) → I n → P n → ℝ

structure NativeAMPState (I P : S → Type*) [∀ n, Fintype (P n)] where
  previous : NativeArrays I P
  current : NativeArrays I P
  previousField : NativeArrays I P
  previousCovariance : (n : S) → NativeCovariance (P n)

noncomputable def nativeAMPInitial (X : NativeArrays I P) : NativeAMPState I P where
  previous := 0
  current := X
  previousField := 0
  previousCovariance := fun _ => ⟨0, by simpa using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix _ _ ℝ))⟩

noncomputable def nativeEmpiricalCovariance
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (X : NativeArrays I P) (n : S) : NativeCovariance (P n) :=
  ⟨nativeModeCovarianceMap C α n (fun m => nativeOverlap (X m) (X m)),
    nativeModeCovarianceMap_posSemidef C α n (hα n) X⟩

noncomputable def nativeAMPJacobian
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (t : ℕ) (z : NativeAMPState I P) (n : S) : EuclideanSpace ℝ (P n × P n) :=
  if t = 0 then 0 else nativeAverageJacobian (f n (t-1))
    (z.previousField n) (z.previousCovariance n)

noncomputable def nativeAMPReaction
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (t : ℕ) (z : NativeAMPState I P) (n : S) : EuclideanSpace ℝ (P n × P n) :=
  nativeModeReactionMap C α n
    (fun m => nativeOverlap (z.previous m) (z.current m))
    (nativeAMPJacobian f t z)

noncomputable def nativeAMPField
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) (n : S) : I n → P n → ℝ :=
  nativeRightMultiply (A n)
      (nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (z.current m))) +
    H z.current n - nativeRightMultiply (z.previous n) (nativeAMPReaction C α f t z n)

noncomputable def nativeAMPStep
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) : NativeAMPState I P where
  previous := z.current
  current := fun n => nativeDenoiseArray (f n t) (nativeAMPField C α f A H t z n)
    (nativeEmpiricalCovariance C α hα z.current n)
  previousField := nativeAMPField C α f A H t z
  previousCovariance := nativeEmpiricalCovariance C α hα z.current

noncomputable def nativeAMPPath
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) :
    ℕ → NativeAMPState I P
  | 0 => nativeAMPInitial X₀
  | t+1 => nativeAMPStep C α hα f A H t (nativeAMPPath C α hα f A X₀ H t)

theorem nativeAMPReaction_zero
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (z : NativeAMPState I P) (n : S) :
    nativeAMPReaction C α f 0 z n = 0 := by
  unfold nativeAMPReaction nativeModeReactionMap coreReactionMap
  apply Finset.sum_eq_zero
  intro m hm
  have hz : nativeAMPJacobian f 0 z m = 0 := by simp [nativeAMPJacobian]
  dsimp only
  rw [hz, map_zero]

theorem nativeAMPJacobian_succ
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) (n : S) :
    nativeAMPJacobian f (t+1) (nativeAMPStep C α hα f A H t z) n =
      nativeAverageJacobian (f n t) (nativeAMPField C α f A H t z n)
        (nativeEmpiricalCovariance C α hα z.current n) := by
  simp [nativeAMPJacobian, nativeAMPStep]

theorem nativeAMPPath_initial
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) :
    (nativeAMPPath C α hα f A X₀ H 0).current = X₀ ∧
      (nativeAMPPath C α hα f A X₀ H 0).previous = 0 := ⟨rfl,rfl⟩

noncomputable def nativeFiniteScale (ν : ℝ) (n : S) : ℝ :=
  (∏ m : {m : S // m ≠ n}, (Fintype.card (I m) : ℝ))/ν

theorem nativeFiniteScale_nonneg (ν : ℝ) (hν : 0 ≤ ν) (n : S) :
    0 ≤ nativeFiniteScale (I := I) ν n := by
  unfold nativeFiniteScale
  exact div_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hν

noncomputable def nativeModeGaussianField
    (C : ((n : S) → P n) → ℝ) (ν : ℝ)
    (G : ((n : S) → I n) → ℝ) (X : NativeArrays I P) (n : S) : I n → P n → ℝ :=
  nativeGaussianField (nativeModeCore C n) ν
    (fun m : {m : S // m ≠ n} => X m) (fun i => G ((Equiv.piSplitAt n I).symm i))

/-- The decomposition used by the recursion is the actual signal-plus-noise
tensor contraction at the finite interaction scale. -/
theorem nativeAMPField_observation [∀ n, Nonempty (I n)]
    (C : ((n : S) → P n) → ℝ) (ν : ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (A : NativeArrays I P) (G : ((n : S) → I n) → ℝ)
    (t : ℕ) (z : NativeAMPState I P) (n : S) (i₀ : I n) (b : P n) :
    nativeAMPField C (nativeFiniteScale (I := I) ν) f A (nativeModeGaussianField C ν G)
      t z n i₀ b =
      (ν⁻¹ * ∑ i : (m : {m : S // m ≠ n}) → I m,
        nativeFullTensor C A ((Equiv.piSplitAt n I).symm (i₀,i)) *
          nativeCoreFeature (nativeModeCore C n) (fun m => z.current m) i b) +
      ((Real.sqrt ν)⁻¹ * ∑ i : (m : {m : S // m ≠ n}) → I m,
        nativeCoreFeature (nativeModeCore C n) (fun m => z.current m) i b *
          G ((Equiv.piSplitAt n I).symm (i₀,i))) -
      ∑ a, z.previous n i₀ a * nativeAMPReaction C (nativeFiniteScale (I := I) ν) f t z n (a,b) := by
  rw [nativeFullTensor_signal_factorization]
  rfl

end Recursion
end AmpLean
