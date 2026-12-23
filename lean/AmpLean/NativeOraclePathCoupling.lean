import AmpLean.NativeOracleCoupling
import AmpLean.NativeAMPPathBounds

/-! Fixed-horizon coupling of the constructed empirical and oracle paths.
The local comparison constants come from the original row-map regularity;
the error recurrence is derived from the updates, rather than assumed. -/

namespace AmpLean
set_option maxHeartbeats 3000000
universe u

noncomputable def nativeCouplingFactor (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => c t*(nativeCouplingFactor c t+1)

theorem nativeCouplingFactor_nonneg (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    0 ≤ nativeCouplingFactor c t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact mul_nonneg (hc t) (add_nonneg ih (by norm_num))

theorem nativeCouplingFactor_monotone (c : ℕ → ℝ) (hc : ∀ t, 1 ≤ c t) :
    Monotone (nativeCouplingFactor c) := by
  apply monotone_nat_of_le_succ
  intro t
  have h := nativeCouplingFactor_nonneg c (fun s => (by norm_num : (0 : ℝ) ≤ 1).trans (hc s)) t
  change nativeCouplingFactor c t ≤ c t*(nativeCouplingFactor c t+1)
  exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc t) (add_nonneg h (by norm_num)))

section Constants
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]

noncomputable def nativeOracleCouplingRate
    (C : ((n : S) → P n) → ℝ) (a R : ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n)) (V : S → ℝ) (t : ℕ) : ℝ :=
  nativeCouplingStepConstant C a R (nativePreviousRowConstant f t R)
    (fun n => nativeLocalRowConstant (f n t) (nativeCovarianceRadius C a R n+R)) V

theorem nativeOracleCouplingRate_one_le
    (C : ((n : S) → P n) → ℝ) (a R : ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n)) (V : S → ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hV : ∀ n, 0 ≤ V n) (t : ℕ) :
    1 ≤ nativeOracleCouplingRate C a R f V t :=
  (nativeCouplingStepConstant_bounds C a R _ _ V ha hR
    (fun _ => nativeLocalRowConstant_nonneg _ _)
    (fun _ => nativeLocalRowConstant_nonneg _ _) hV).1

end Constants

section Path
variable {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField

theorem nativeAMPPath_oracle_difference
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (a R ε : ℝ) (ha : 0 ≤ a) (hα : ∀ n, |α n| ≤ a) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (V : S → ℝ) (hV : ∀ n, 0 ≤ V n)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hz : ∀ t ≤ T, NativeAMPStateBound (nativeAMPPath C α hα0 f A X₀ H t) R)
    (hw : ∀ t ≤ T, NativeAMPStateBound (nativeOraclePath f Θ Ω K A X₀ H t) R)
    (hH : ∀ X Y : NativeArrays I P, ∀ δ ≥ 0,
      (∀ n, normalizedFrobenius (X n) ≤ R) →
      (∀ n, normalizedFrobenius (Y n) ≤ R) →
      (∀ n, normalizedFrobenius (X n-Y n) ≤ δ) → ∀ n,
      normalizedFrobenius (H X n-H Y n) ≤ V n*δ)
    (hres : ∀ t < T, NativeOracleCoefficientResidual C α f Θ Ω K A t
      (nativeOraclePath f Θ Ω K A X₀ H t) ε)
    (t : ℕ) (ht : t ≤ T) :
    NativeAMPStateError (nativeAMPPath C α hα0 f A X₀ H t)
      (nativeOraclePath f Θ Ω K A X₀ H t)
      (nativeCouplingFactor (nativeOracleCouplingRate C a R f V) t*ε) := by
  induction t with
  | zero => simpa only [nativeAMPPath, nativeOraclePath, nativeCouplingFactor, zero_mul]
      using NativeAMPStateError.refl (nativeAMPInitial X₀)
  | succ t ih =>
    have htT : t < T := by omega
    have ht' : t ≤ T := by omega
    let z := nativeAMPPath C α hα0 f A X₀ H t
    let w := nativeOraclePath f Θ Ω K A X₀ H t
    let c := nativeOracleCouplingRate C a R f V
    let δ := nativeCouplingFactor c t*ε
    have hc : ∀ s, 0 ≤ c s := fun s =>
      (by norm_num : (0 : ℝ) ≤ 1).trans (nativeOracleCouplingRate_one_le C a R f V ha hR hV s)
    have hδ : 0 ≤ δ := mul_nonneg (nativeCouplingFactor_nonneg c hc t) hε
    have hzw : NativeAMPStateError z w δ := ih ht'
    have hp (n : S) : NativeRowMapBounds (f n (t-1)) R (nativePreviousRowConstant f t R n) :=
      nativeLocalRowConstant_bounds _ (hf n (t-1) (by omega)) R hR
    have hn (n : S) : NativeRowMapBounds (f n t) (nativeCovarianceRadius C a R n+R)
        (nativeLocalRowConstant (f n t) (nativeCovarianceRadius C a R n+R)) :=
      nativeLocalRowConstant_bounds _ (hf n t htT) _
        (add_nonneg (nativeCovarianceRadius_nonneg C a R ha n) hR)
    have hstep := nativeAMPStep_oracle_difference C α hα0 a R δ ε ha hα hR hδ hε f Θ Ω K A H t z w
      (nativePreviousRowConstant f t R)
      (fun n => nativeLocalRowConstant (f n t) (nativeCovarianceRadius C a R n+R)) V hV hp hn
      (hz t ht') (hw t ht') (hw (t+1) ht) hA hzw
      (hH z.current w.current δ hδ (fun n => (hz t ht' n).2.1)
        (fun n => (hw t ht' n).2.1) (fun n => (hzw n).2.1)) (hres t htT)
    have he : c t*(δ+ε) = nativeCouplingFactor c (t+1)*ε := by
      dsimp only [δ, nativeCouplingFactor]
      ring
    change NativeAMPStateError (nativeAMPStep C α hα0 f A H t z)
      (nativeOracleStep f Θ Ω K A H t w) (c t*(δ+ε)) at hstep
    rw [he] at hstep
    exact hstep

theorem nativeAMPPath_oracle_gaussian_difference
    (C : ((n : S) → P n) → ℝ) (ν a Z R ε : ℝ) (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hα : ∀ n, |nativeFiniteScale (I := I) ν n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeSpectralRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (G : ((n : S) → I n) → ℝ)
    (hG : NativeModeTensorGood G)
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hz : ∀ t ≤ T, NativeAMPStateBound
      (nativeAMPPath C (nativeFiniteScale (I := I) ν) (nativeFiniteScale_nonneg ν hν)
        f A X₀ (nativeModeGaussianField C ν G) t) R)
    (hw : ∀ t ≤ T, NativeAMPStateBound
      (nativeOraclePath f Θ Ω K A X₀ (nativeModeGaussianField C ν G) t) R)
    (hres : ∀ t < T, NativeOracleCoefficientResidual C (nativeFiniteScale (I := I) ν)
      f Θ Ω K A t (nativeOraclePath f Θ Ω K A X₀ (nativeModeGaussianField C ν G) t) ε) :
    ∀ t ≤ T, NativeAMPStateError
      (nativeAMPPath C (nativeFiniteScale (I := I) ν) (nativeFiniteScale_nonneg ν hν)
        f A X₀ (nativeModeGaussianField C ν G) t)
      (nativeOraclePath f Θ Ω K A X₀ (nativeModeGaussianField C ν G) t)
      (nativeCouplingFactor (nativeOracleCouplingRate C a R f
        (fun n => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1))) T*ε) := by
  let V := fun n : S => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1)
  have hV : ∀ n, 0 ≤ V n := fun n =>
    mul_nonneg (mul_nonneg hZ (Nat.cast_nonneg _)) (pow_nonneg hR _)
  intro t ht
  have h := nativeAMPPath_oracle_difference C (nativeFiniteScale (I := I) ν)
    (nativeFiniteScale_nonneg ν hν) a R ε ha hα hR hε f T
    (fun n t ht => (hf n t ht).to_frobenius) Θ Ω K A X₀ (nativeModeGaussianField C ν G)
    V hV hA hz hw
    (fun X Y δ hδ hX hY hXY => nativeModeGaussianField_good_difference C ν Z R δ
      hR hδ G hG hscale X Y hX hY hXY) hres t ht
  exact h.mono (mul_le_mul_of_nonneg_right
    (nativeCouplingFactor_monotone _ (nativeOracleCouplingRate_one_le C a R f V ha hR hV) ht) hε)

end Path
end AmpLean
