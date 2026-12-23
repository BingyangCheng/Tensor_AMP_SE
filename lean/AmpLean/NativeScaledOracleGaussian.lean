import AmpLean.NativeScaledOracle
import AmpLean.NativeModeFieldEvent

/-! A common rectangular Gaussian tensor event controls the H/cH oracle
comparison and both oracle radii. All constants are independent of
ambient row counts. Only the specified finite horizon needs regularity. -/

namespace AmpLean
set_option maxHeartbeats 3200000
universe u

section Radius
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]

noncomputable def nativeOracleScaleJointRadius
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (Z E M : ℝ) (T : ℕ) : ℝ :=
  E+∑ t : Fin (T+1), (nativeOraclePathRadius f Θ Ω K Z E t +
    nativeOraclePathRadius f Θ Ω K (M*Z) E t)

theorem nativeOracleScaleJointRadius_bounds
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (Z E M : ℝ)
    (hZ : 0 ≤ Z) (hE : 0 ≤ E) (hM : 0 ≤ M) (T : ℕ) :
    E ≤ nativeOracleScaleJointRadius f Θ Ω K Z E M T ∧ ∀ t ≤ T,
      nativeOraclePathRadius f Θ Ω K Z E t ≤ nativeOracleScaleJointRadius f Θ Ω K Z E M T ∧
      nativeOraclePathRadius f Θ Ω K (M*Z) E t ≤ nativeOracleScaleJointRadius f Θ Ω K Z E M T := by
  have hp := nativeOraclePathRadius_nonneg f Θ Ω K Z E hZ hE
  have ho := nativeOraclePathRadius_nonneg f Θ Ω K (M*Z) E (mul_nonneg hM hZ) hE
  have hs : 0 ≤ ∑ t : Fin (T+1), (nativeOraclePathRadius f Θ Ω K Z E t +
      nativeOraclePathRadius f Θ Ω K (M*Z) E t) :=
    Finset.sum_nonneg (fun t _ => add_nonneg (hp t) (ho t))
  refine ⟨le_add_of_nonneg_right hs,?_⟩
  intro t ht
  have hn := Finset.single_le_sum
    (f := fun s : Fin (T+1) => nativeOraclePathRadius f Θ Ω K Z E s +
      nativeOraclePathRadius f Θ Ω K (M*Z) E s)
    (fun s _ => add_nonneg (hp s) (ho s)) (Finset.mem_univ (⟨t,by omega⟩ : Fin (T+1)))
  dsimp only at hn
  unfold nativeOracleScaleJointRadius
  constructor <;> linarith [hp t,ho t]

end Radius

section GaussianPaths
variable {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (P n)]

attribute [local irreducible] nativeOraclePath nativeModeGaussianField

theorem nativeOracleScaledPath_gaussian_radius
    (C : ((n : S) → P n) → ℝ) (ν c Z E M : ℝ)
    (hZ : 0 ≤ Z) (hE : 0 ≤ E) (hM : 0 ≤ M) (hc : |c| ≤ M)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (G : ((n : S) → I n) → ℝ)
    (hG : NativeModeTensorGood G)
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ E)
    (hX : ∀ n, normalizedFrobenius (X₀ n) ≤ E) :
    ∀ t ≤ T,
      NativeAMPStateBound (nativeOraclePath f Θ Ω K A X₀ (nativeModeGaussianField C ν G) t)
        (nativeOracleScaleJointRadius f Θ Ω K Z E M T) ∧
      NativeAMPStateBound (nativeOraclePath f Θ Ω K A X₀
        (nativeScaledOperator c (nativeModeGaussianField C ν G)) t)
        (nativeOracleScaleJointRadius f Θ Ω K Z E M T) := by
  have hrad := nativeOracleScaleJointRadius_bounds f Θ Ω K Z E M hZ hE hM T
  have hH := nativeModeGaussianField_good_bound C ν Z G hG hscale
  have hscaled : ∀ R ≥ 0, ∀ X : NativeArrays I P,
      (∀ n, normalizedFrobenius (X n) ≤ R) → ∀ n,
      normalizedFrobenius (nativeScaledOperator c (nativeModeGaussianField C ν G) X n) ≤
        (M*Z)*R^Fintype.card {m : S // m ≠ n} := by
    intro R hR X hX n
    change normalizedFrobenius (c • nativeModeGaussianField C ν G X n) ≤ _
    rw [normalizedFrobenius_smul]
    calc
      _ ≤ M*(Z*R^Fintype.card {m : S // m ≠ n}) :=
        mul_le_mul hc (hH R hR X hX n) (normalizedFrobenius_nonneg _) hM
      _ = _ := by ring
  intro t ht
  exact ⟨(nativeOraclePath_radius_bound f T hf Θ Ω K Z E hZ hE A X₀
      (nativeModeGaussianField C ν G) hA hX hH t ht).mono (hrad.2 t ht).1,
    (nativeOraclePath_radius_bound f T hf Θ Ω K (M*Z) E (mul_nonneg hM hZ) hE A X₀
      (nativeScaledOperator c (nativeModeGaussianField C ν G)) hA hX hscaled t ht).mono
        (hrad.2 t ht).2⟩

theorem nativeOraclePath_scaled_gaussian_difference
    (C : ((n : S) → P n) → ℝ) (ν c Z R : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (G : ((n : S) → I n) → ℝ) (hG : NativeModeTensorGood G)
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z)
    (hz : ∀ t ≤ T, NativeAMPStateBound
      (nativeOraclePath f Θ Ω K A X₀ (nativeModeGaussianField C ν G) t) R)
    (hw : ∀ t ≤ T, NativeAMPStateBound
      (nativeOraclePath f Θ Ω K A X₀ (nativeScaledOperator c (nativeModeGaussianField C ν G)) t) R) :
    ∀ t ≤ T, NativeAMPStateError
      (nativeOraclePath f Θ Ω K A X₀ (nativeModeGaussianField C ν G) t)
      (nativeOraclePath f Θ Ω K A X₀ (nativeScaledOperator c (nativeModeGaussianField C ν G)) t)
      (nativeCouplingFactor (nativeOracleScaleRate f Ω K
        (fun n => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1))
        (fun n => Z*R^Fintype.card {m : S // m ≠ n})) T*|1-c|) := by
  let V := fun n : S => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1)
  let B := fun n : S => Z*R^Fintype.card {m : S // m ≠ n}
  have hV : ∀ n, 0 ≤ V n := fun n =>
    mul_nonneg (mul_nonneg hZ (Nat.cast_nonneg _)) (pow_nonneg hR _)
  have hB : ∀ n, 0 ≤ B n := fun n => mul_nonneg hZ (pow_nonneg hR _)
  intro t ht
  have he := nativeOraclePath_scaled_difference f T hf Θ Ω K A X₀ (nativeModeGaussianField C ν G)
    c R V B hV hB hz hw
    (fun X Y δ hδ hX hY hXY => nativeModeGaussianField_good_difference C ν Z R δ
      hR hδ G hG hscale X Y hX hY hXY)
    (fun X hX => nativeModeGaussianField_good_bound C ν Z G hG hscale R hR X hX) t ht
  exact he.mono (mul_le_mul_of_nonneg_right
    (nativeCouplingFactor_monotone _ (fun s => (nativeOracleScaleRate_bounds f Ω K V B hV hB s).1) ht)
    (abs_nonneg _))

end GaussianPaths
end AmpLean
