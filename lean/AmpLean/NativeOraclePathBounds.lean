import AmpLean.NativeOracleRecursion
import AmpLean.NativeAMPPathBounds

/-! Explicit finite-horizon oracle radii. The prescribed finite-dimensional
coefficients enter the constants through their actual norms; no empirical
coefficient bound or oracle row-law theorem is used. -/

namespace AmpLean
set_option maxHeartbeats 2800000

section Constants
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]

noncomputable def nativeOracleFieldRadius
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (Z R : ℝ) (t : ℕ) (n : S) : ℝ :=
  R*‖Θ t n‖ + Z*R^Fintype.card {m : S // m ≠ n} + R*‖Ω t n‖

noncomputable def nativeOracleStepRadius
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Z R : ℝ) (t : ℕ) (n : S) : ℝ :=
  ‖(K t n).val‖ + nativeOracleFieldRadius Θ Ω Z R t n +
    2*nativeLocalRowConstant (f n t) ‖(K t n).val‖*(1+nativeOracleFieldRadius Θ Ω Z R t n)

noncomputable def nativeOraclePathRadius
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (Z E : ℝ) : ℕ → ℝ
  | 0 => E
  | t+1 => let R := nativeOraclePathRadius f Θ Ω K Z E t
           R+∑ n, nativeOracleStepRadius f Θ Ω K Z R t n

theorem nativeOracleFieldRadius_nonneg
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (Z R : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (t : ℕ) (n : S) :
    0 ≤ nativeOracleFieldRadius Θ Ω Z R t n := by
  unfold nativeOracleFieldRadius
  positivity

theorem nativeOracleStepRadius_nonneg
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Z R : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (t : ℕ) (n : S) :
    0 ≤ nativeOracleStepRadius f Θ Ω K Z R t n := by
  have hF := nativeOracleFieldRadius_nonneg Θ Ω Z R hZ hR t n
  have hL := nativeLocalRowConstant_nonneg (f n t) ‖(K t n).val‖
  unfold nativeOracleStepRadius
  positivity

theorem nativeOraclePathRadius_nonneg
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Z E : ℝ) (hZ : 0 ≤ Z) (hE : 0 ≤ E) (t : ℕ) :
    0 ≤ nativeOraclePathRadius f Θ Ω K Z E t := by
  induction t with
  | zero => exact hE
  | succ t ih => exact add_nonneg ih (Finset.sum_nonneg (fun n _ =>
      nativeOracleStepRadius_nonneg f Θ Ω K Z _ hZ ih t n))

theorem nativeOraclePathRadius_ge_initial
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Z E : ℝ) (hZ : 0 ≤ Z) (hE : 0 ≤ E) (t : ℕ) :
    E ≤ nativeOraclePathRadius f Θ Ω K Z E t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun n _ =>
      nativeOracleStepRadius_nonneg f Θ Ω K Z _ hZ
        (nativeOraclePathRadius_nonneg f Θ Ω K Z E hZ hE t) t n)))

end Constants

section Path
variable {S : Type*} {I P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

omit [∀ n, Nonempty (I n)] in
theorem nativeOracleField_bound
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) (Z R : ℝ)
    (hz : NativeAMPStateBound z R)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hH : ∀ n, normalizedFrobenius (H z.current n) ≤ Z*R^Fintype.card {m : S // m ≠ n})
    (n : S) :
    normalizedFrobenius (nativeOracleField Θ Ω A H t z n) ≤ nativeOracleFieldRadius Θ Ω Z R t n := by
  unfold nativeOracleField
  rw [sub_eq_add_neg]
  apply (normalizedFrobenius_triangle _ _).trans
  rw [normalizedFrobenius_neg]
  exact add_le_add ((normalizedFrobenius_triangle _ _).trans (add_le_add
    ((normalizedFrobenius_right_multiply _ _).trans
      (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))) (hH n)))
    ((normalizedFrobenius_right_multiply _ _).trans
      (mul_le_mul_of_nonneg_right (hz n).1 (norm_nonneg _)))

attribute [local irreducible] nativeDenoiseArray nativeOracleField

theorem nativeOraclePath_radius_bound
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (Z E : ℝ) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ E)
    (hX : ∀ n, normalizedFrobenius (X₀ n) ≤ E)
    (hH : ∀ R ≥ 0, ∀ X : NativeArrays I P,
      (∀ n, normalizedFrobenius (X n) ≤ R) → ∀ n,
      normalizedFrobenius (H X n) ≤ Z*R^Fintype.card {m : S // m ≠ n})
    (t : ℕ) (ht : t ≤ T) :
    NativeAMPStateBound (nativeOraclePath f Θ Ω K A X₀ H t)
      (nativeOraclePathRadius f Θ Ω K Z E t) := by
  induction t with
  | zero => exact nativeAMPInitial_bound X₀ E hE hX
  | succ t ih =>
    have htT : t < T := by omega
    let R := nativeOraclePathRadius f Θ Ω K Z E t
    let z := nativeOraclePath f Θ Ω K A X₀ H t
    have hR : 0 ≤ R := nativeOraclePathRadius_nonneg f Θ Ω K Z E hZ hE t
    have hER : E ≤ R := nativeOraclePathRadius_ge_initial f Θ Ω K Z E hZ hE t
    have hz : NativeAMPStateBound z R := ih (by omega)
    have hfield (n : S) := nativeOracleField_bound Θ Ω A H t z Z R hz
      (fun n => (hA n).trans hER) (hH R hR z.current (fun n => (hz n).2.1)) n
    have hterm (n : S) : 0 ≤ nativeOracleStepRadius f Θ Ω K Z R t n :=
      nativeOracleStepRadius_nonneg f Θ Ω K Z R hZ hR t n
    have hsum : 0 ≤ ∑ n, nativeOracleStepRadius f Θ Ω K Z R t n :=
      Finset.sum_nonneg (fun n _ => hterm n)
    intro n
    have hsingle : nativeOracleStepRadius f Θ Ω K Z R t n ≤
        ∑ m, nativeOracleStepRadius f Θ Ω K Z R t m :=
      Finset.single_le_sum (fun m _ => hterm m) (Finset.mem_univ n)
    have hmap := nativeLocalRowConstant_bounds (f n t) (hf n t htT) ‖(K t n).val‖ (norm_nonneg _)
    have hden := (nativeDenoiseArray_growth hmap (nativeOracleField Θ Ω A H t z n) (K t n) le_rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hfield n) 1)
        (mul_nonneg (by norm_num) hmap.constant_nonneg))
    have hF0 := nativeOracleFieldRadius_nonneg Θ Ω Z R hZ hR t n
    have hX0 : 0 ≤ 2*nativeLocalRowConstant (f n t) ‖(K t n).val‖*
        (1+nativeOracleFieldRadius Θ Ω Z R t n) := by
      have hL := hmap.constant_nonneg
      positivity
    change normalizedFrobenius (z.current n) ≤ R+_ ∧
      normalizedFrobenius (nativeDenoiseArray (f n t) (nativeOracleField Θ Ω A H t z n) (K t n)) ≤ R+_ ∧
      normalizedFrobenius (nativeOracleField Θ Ω A H t z n) ≤ R+_ ∧ ‖(K t n).val‖ ≤ R+_
    change ‖(K t n).val‖ + nativeOracleFieldRadius Θ Ω Z R t n +
      2*nativeLocalRowConstant (f n t) ‖(K t n).val‖*(1+nativeOracleFieldRadius Θ Ω Z R t n) ≤
      ∑ m, nativeOracleStepRadius f Θ Ω K Z R t m at hsingle
    refine ⟨(hz n).2.1.trans (le_add_of_nonneg_right hsum),?_,?_,?_⟩
    · have hK := norm_nonneg (K t n).val
      linarith
    · have hF := hfield n
      have hK := norm_nonneg (K t n).val
      linarith
    · linarith

end Path
end AmpLean
