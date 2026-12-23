import AmpLean.NativeOraclePathCoupling
import AmpLean.NativeOraclePathBounds

/-! A pathwise comparison of two population-coefficient oracles whose
operators are H and c H. The same initialization and coefficients are
used in both paths. The operator-scale error is derived explicitly, and
the two paths save exactly the same covariance after every update. -/

namespace AmpLean
set_option maxHeartbeats 3200000

theorem normalizedFrobenius_smul {I P : Type*} [Fintype I] [Fintype P]
    (c : ℝ) (X : I → P → ℝ) :
    normalizedFrobenius (c • X) = |c| * normalizedFrobenius X := by
  have he : matrixEuclidean (c • X) = c • matrixEuclidean X := by ext ip; rfl
  simp only [normalizedFrobenius, he, norm_smul, Real.norm_eq_abs]
  ring

def nativeScaledOperator {S : Type*} {I P : S → Type*}
    (c : ℝ) (H : NativeArrays I P → NativeArrays I P) :
    NativeArrays I P → NativeArrays I P := fun X => c • H X

theorem nativeScaledOperator_difference
    {S : Type*} {I P : S → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (P n)]
    (H : NativeArrays I P → NativeArrays I P) (c : ℝ) (X Y : NativeArrays I P) (n : S) :
    normalizedFrobenius (H X n-nativeScaledOperator c H Y n) ≤
      normalizedFrobenius (H X n-H Y n) + |1-c| * normalizedFrobenius (H Y n) := by
  have he : H X n-nativeScaledOperator c H Y n = (H X n-H Y n)+(1-c) • H Y n := by
    funext i p
    simp only [nativeScaledOperator, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact (normalizedFrobenius_triangle _ _).trans (by rw [normalizedFrobenius_smul])

section Constants
variable {S : Type*} {P : S → Type*} [Fintype S] [∀ n, Fintype (P n)]

noncomputable def nativeOracleScaleFieldConstant
    (Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (V B : S → ℝ) (t : ℕ) (n : S) : ℝ := V n+‖Ω t n‖+B n

noncomputable def nativeOracleScaleRate
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (V B : S → ℝ) (t : ℕ) : ℝ :=
  1+∑ n, (nativeOracleScaleFieldConstant Ω V B t n +
    nativeLocalRowConstant (f n t) ‖(K t n).val‖*nativeOracleScaleFieldConstant Ω V B t n)

theorem nativeOracleScaleRate_bounds
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (V B : S → ℝ)
    (hV : ∀ n, 0 ≤ V n) (hB : ∀ n, 0 ≤ B n) (t : ℕ) :
    1 ≤ nativeOracleScaleRate f Ω K V B t ∧ ∀ n,
      nativeOracleScaleFieldConstant Ω V B t n ≤ nativeOracleScaleRate f Ω K V B t ∧
      nativeLocalRowConstant (f n t) ‖(K t n).val‖*nativeOracleScaleFieldConstant Ω V B t n ≤
        nativeOracleScaleRate f Ω K V B t := by
  have hF (n : S) : 0 ≤ nativeOracleScaleFieldConstant Ω V B t n :=
    add_nonneg (add_nonneg (hV n) (norm_nonneg _)) (hB n)
  have hL (n : S) := nativeLocalRowConstant_nonneg (f n t) ‖(K t n).val‖
  have hs : 0 ≤ ∑ n, (nativeOracleScaleFieldConstant Ω V B t n +
      nativeLocalRowConstant (f n t) ‖(K t n).val‖*nativeOracleScaleFieldConstant Ω V B t n) :=
    Finset.sum_nonneg (fun n _ => add_nonneg (hF n) (mul_nonneg (hL n) (hF n)))
  refine ⟨by unfold nativeOracleScaleRate; linarith,?_⟩
  intro n
  have hn := Finset.single_le_sum
    (f := fun m => nativeOracleScaleFieldConstant Ω V B t m +
      nativeLocalRowConstant (f m t) ‖(K t m).val‖*nativeOracleScaleFieldConstant Ω V B t m)
    (fun m _ => add_nonneg (hF m) (mul_nonneg (hL m) (hF m))) (Finset.mem_univ n)
  dsimp only at hn
  unfold nativeOracleScaleRate
  constructor <;> linarith [hF n, mul_nonneg (hL n) (hF n)]

end Constants

section Paths
variable {S : Type*} {I P : S → Type*}
    [Fintype S] [∀ n, Fintype (I n)]
    [∀ n, Fintype (P n)]

attribute [local irreducible] nativeDenoiseArray nativeOracleField

theorem nativeOracleStep_scaled_difference
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z w : NativeAMPState I P) (c δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hscale : |1-c| ≤ ε) (V B : S → ℝ) (hV : ∀ n, 0 ≤ V n) (hB : ∀ n, 0 ≤ B n)
    (hf : ∀ n, NativeRowMapRegular (f n t)) (hzw : NativeAMPStateError z w δ)
    (hH : ∀ n, normalizedFrobenius (H z.current n-H w.current n) ≤ V n*δ)
    (hval : ∀ n, normalizedFrobenius (H w.current n) ≤ B n) :
    NativeAMPStateError (nativeOracleStep f Θ Ω K A H t z)
      (nativeOracleStep f Θ Ω K A (nativeScaledOperator c H) t w)
      (nativeOracleScaleRate f Ω K V B t*(δ+ε)) := by
  have hconst := nativeOracleScaleRate_bounds f Ω K V B hV hB t
  have hs : 0 ≤ δ+ε := add_nonneg hδ hε
  have hprev : δ ≤ nativeOracleScaleRate f Ω K V B t*(δ+ε) := by
    calc
      δ ≤ δ+ε := le_add_of_nonneg_right hε
      _ = 1*(δ+ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst.1 hs
  intro n
  have hfield : normalizedFrobenius
      (nativeOracleField Θ Ω A H t z n-
        nativeOracleField Θ Ω A (nativeScaledOperator c H) t w n) ≤
      nativeOracleScaleFieldConstant Ω V B t n*(δ+ε) := by
    apply (nativeOracleField_difference Θ Ω A H (nativeScaledOperator c H) t z w n).trans
    have hnoise := (nativeScaledOperator_difference H c z.current w.current n).trans
      (add_le_add (hH n) (mul_le_mul hscale (hval n) (normalizedFrobenius_nonneg _) hε))
    calc
      _ ≤ V n*δ+ε*B n+δ*‖Ω t n‖ := add_le_add hnoise
        (mul_le_mul_of_nonneg_right (hzw n).1 (norm_nonneg _))
      _ = (V n+‖Ω t n‖)*δ+B n*ε := by ring
      _ ≤ _ := nonneg_split_error_bound _ _ δ ε
        (add_nonneg (hV n) (norm_nonneg _)) (hB n) hδ hε
  have hmap := nativeLocalRowConstant_bounds (f n t) (hf n) ‖(K t n).val‖ (norm_nonneg _)
  have hden := (nativeDenoiseArray_field_difference hmap
    (nativeOracleField Θ Ω A H t z n)
    (nativeOracleField Θ Ω A (nativeScaledOperator c H) t w n) (K t n) le_rfl).trans
    (mul_le_mul_of_nonneg_left hfield hmap.constant_nonneg)
  refine ⟨(hzw n).2.1.trans hprev,?_,?_,?_⟩
  · apply hden.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hconst.2 n).2 hs
  · exact hfield.trans (mul_le_mul_of_nonneg_right (hconst.2 n).1 hs)
  · change ‖(K t n).val-(K t n).val‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hconst.1) hs

theorem nativeOraclePath_scaled_difference
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (c R : ℝ) (V B : S → ℝ) (hV : ∀ n, 0 ≤ V n) (hB : ∀ n, 0 ≤ B n)
    (hz : ∀ t ≤ T, NativeAMPStateBound (nativeOraclePath f Θ Ω K A X₀ H t) R)
    (hw : ∀ t ≤ T, NativeAMPStateBound
      (nativeOraclePath f Θ Ω K A X₀ (nativeScaledOperator c H) t) R)
    (hH : ∀ X Y : NativeArrays I P, ∀ δ ≥ 0,
      (∀ n, normalizedFrobenius (X n) ≤ R) →
      (∀ n, normalizedFrobenius (Y n) ≤ R) →
      (∀ n, normalizedFrobenius (X n-Y n) ≤ δ) → ∀ n,
      normalizedFrobenius (H X n-H Y n) ≤ V n*δ)
    (hval : ∀ X : NativeArrays I P,
      (∀ n, normalizedFrobenius (X n) ≤ R) → ∀ n, normalizedFrobenius (H X n) ≤ B n)
    (t : ℕ) (ht : t ≤ T) :
    NativeAMPStateError (nativeOraclePath f Θ Ω K A X₀ H t)
      (nativeOraclePath f Θ Ω K A X₀ (nativeScaledOperator c H) t)
      (nativeCouplingFactor (nativeOracleScaleRate f Ω K V B) t*|1-c|) := by
  induction t with
  | zero => simpa only [nativeOraclePath, nativeCouplingFactor, zero_mul] using
      NativeAMPStateError.refl (nativeAMPInitial X₀)
  | succ t ih =>
      have htT : t < T := by omega
      have ht' : t ≤ T := by omega
      let z := nativeOraclePath f Θ Ω K A X₀ H t
      let w := nativeOraclePath f Θ Ω K A X₀ (nativeScaledOperator c H) t
      let rate := nativeOracleScaleRate f Ω K V B
      let δ := nativeCouplingFactor rate t*|1-c|
      have hδ : 0 ≤ δ := mul_nonneg (nativeCouplingFactor_nonneg rate
        (fun s => (by norm_num : (0 : ℝ) ≤ 1).trans
          (nativeOracleScaleRate_bounds f Ω K V B hV hB s).1) t) (abs_nonneg _)
      have he : NativeAMPStateError z w δ := ih ht'
      have hstep := nativeOracleStep_scaled_difference f Θ Ω K A H t z w c δ |1-c|
        hδ (abs_nonneg _) le_rfl V B hV hB (fun n => hf n t htT) he
        (hH z.current w.current δ hδ (fun n => (hz t ht' n).2.1)
          (fun n => (hw t ht' n).2.1) (fun n => (he n).2.1))
        (hval w.current (fun n => (hw t ht' n).2.1))
      have hfactor : rate t*(δ+|1-c|) = nativeCouplingFactor rate (t+1)*|1-c| := by
        dsimp only [δ,nativeCouplingFactor]
        ring
      change NativeAMPStateError (nativeOracleStep f Θ Ω K A H t z)
        (nativeOracleStep f Θ Ω K A (nativeScaledOperator c H) t w) (rate t*(δ+|1-c|)) at hstep
      rw [hfactor] at hstep
      exact hstep

end Paths
end AmpLean
