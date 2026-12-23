import AmpLean.NativeOracleRecursion
import AmpLean.NativeAMPFieldStability

/-! A concrete one-step comparison of empirical AMP and the prescribed-
coefficient oracle. Coefficient residuals are evaluated only on the oracle;
the empirical path enters through the already proved local difference bounds. -/

namespace AmpLean
set_option maxHeartbeats 2800000
universe u

theorem nonneg_split_error_bound (A B δ ε : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    A*δ+B*ε ≤ (A+B)*(δ+ε) := by
  nlinarith [mul_nonneg hA hε, mul_nonneg hB hδ]

section Constants
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]

noncomputable def nativeCouplingFieldConstant
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L V : S → ℝ) (n : S) : ℝ :=
  nativeEmpiricalFieldLipschitz C a R L V n+2*R

noncomputable def nativeCouplingCovarianceConstant
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (n : S) : ℝ :=
  nativeCoreLipschitz C a R n*(2*R)+1

noncomputable def nativeCouplingIterateConstant
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L Lnext V : S → ℝ) (n : S) : ℝ :=
  Lnext n*nativeCouplingFieldConstant C a R L V n +
    2*Lnext n*nativeCouplingCovarianceConstant C a R n*(1+R)

noncomputable def nativeCouplingStepConstant
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L Lnext V : S → ℝ) : ℝ :=
  1+∑ n, (nativeCouplingFieldConstant C a R L V n +
    nativeCouplingCovarianceConstant C a R n + nativeCouplingIterateConstant C a R L Lnext V n)

theorem nativeCouplingConstants_nonneg
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L Lnext V : S → ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hL : ∀ n, 0 ≤ L n)
    (hN : ∀ n, 0 ≤ Lnext n) (hV : ∀ n, 0 ≤ V n) (n : S) :
    0 ≤ nativeCouplingFieldConstant C a R L V n ∧
    0 ≤ nativeCouplingCovarianceConstant C a R n ∧
    0 ≤ nativeCouplingIterateConstant C a R L Lnext V n := by
  have hF : 0 ≤ nativeCouplingFieldConstant C a R L V n :=
    add_nonneg (nativeEmpiricalFieldLipschitz_nonneg C a R L V ha hR hL hV n) (by positivity)
  have hK : 0 ≤ nativeCouplingCovarianceConstant C a R n :=
    add_nonneg (mul_nonneg (nativeCoreLipschitz_nonneg C a R ha n) (by positivity)) (by norm_num)
  refine ⟨hF,hK,?_⟩
  unfold nativeCouplingIterateConstant
  exact add_nonneg (mul_nonneg (hN n) hF)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hN n)) hK) (by positivity))

theorem nativeCouplingStepConstant_bounds
    (C : ((n : S) → P n) → ℝ) (a R : ℝ) (L Lnext V : S → ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hL : ∀ n, 0 ≤ L n)
    (hN : ∀ n, 0 ≤ Lnext n) (hV : ∀ n, 0 ≤ V n) :
    1 ≤ nativeCouplingStepConstant C a R L Lnext V ∧ ∀ n,
    nativeCouplingFieldConstant C a R L V n ≤ nativeCouplingStepConstant C a R L Lnext V ∧
    nativeCouplingCovarianceConstant C a R n ≤ nativeCouplingStepConstant C a R L Lnext V ∧
    nativeCouplingIterateConstant C a R L Lnext V n ≤ nativeCouplingStepConstant C a R L Lnext V := by
  have hn := nativeCouplingConstants_nonneg C a R L Lnext V ha hR hL hN hV
  have hs : 0 ≤ ∑ n, (nativeCouplingFieldConstant C a R L V n+
      nativeCouplingCovarianceConstant C a R n+nativeCouplingIterateConstant C a R L Lnext V n) :=
    Finset.sum_nonneg (fun n _ => add_nonneg (add_nonneg (hn n).1 (hn n).2.1) (hn n).2.2)
  refine ⟨by unfold nativeCouplingStepConstant; linarith, ?_⟩
  intro n
  have hsingle := Finset.single_le_sum
    (f := fun m => nativeCouplingFieldConstant C a R L V m+
      nativeCouplingCovarianceConstant C a R m+nativeCouplingIterateConstant C a R L Lnext V m)
    (fun m _ => add_nonneg (add_nonneg (hn m).1 (hn m).2.1) (hn m).2.2) (Finset.mem_univ n)
  rcases hn n with ⟨hf,hk,hx⟩
  dsimp only at hsingle
  unfold nativeCouplingStepConstant
  constructor
  · linarith
  constructor <;> linarith

end Constants

section Step
variable {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

def NativeOracleCoefficientResidual
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A : NativeArrays I P) (t : ℕ) (w : NativeAMPState I P) (ε : ℝ) : Prop :=
  ∀ n,
    ‖nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (w.current m))-Θ t n‖ ≤ ε ∧
    ‖nativeModeCovarianceMap C α n (fun m => nativeOverlap (w.current m) (w.current m))-(K t n).val‖ ≤ ε ∧
    ‖nativeAMPReaction C α f t w n-Ω t n‖ ≤ ε

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField

theorem nativeAMPStep_oracle_difference
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (a R δ ε : ℝ) (ha : 0 ≤ a) (hα : ∀ n, |α n| ≤ a)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z w : NativeAMPState I P) (L Lnext V : S → ℝ)
    (hV : ∀ n, 0 ≤ V n)
    (hf : ∀ n, NativeRowMapBounds (f n (t-1)) R (L n))
    (hnext : ∀ n, NativeRowMapBounds (f n t) (nativeCovarianceRadius C a R n+R) (Lnext n))
    (hz : NativeAMPStateBound z R) (hw : NativeAMPStateBound w R)
    (hw' : NativeAMPStateBound (nativeOracleStep f Θ Ω K A H t w) R)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ R)
    (hzw : NativeAMPStateError z w δ)
    (hH : ∀ n, normalizedFrobenius (H z.current n-H w.current n) ≤ V n*δ)
    (hres : NativeOracleCoefficientResidual C α f Θ Ω K A t w ε) :
    NativeAMPStateError (nativeAMPStep C α hα0 f A H t z)
      (nativeOracleStep f Θ Ω K A H t w)
      (nativeCouplingStepConstant C a R L Lnext V*(δ+ε)) := by
  have hL : ∀ n, 0 ≤ L n := fun n => (hf n).constant_nonneg
  have hN : ∀ n, 0 ≤ Lnext n := fun n => (hnext n).constant_nonneg
  have hconst := nativeCouplingStepConstant_bounds C a R L Lnext V ha hR hL hN hV
  have hs : 0 ≤ δ+ε := add_nonneg hδ hε
  intro n
  have hF0 := nativeEmpiricalFieldLipschitz_nonneg C a R L V ha hR hL hV n
  have hK0 := nativeCoreLipschitz_nonneg C a R ha n
  have hnonneg := nativeCouplingConstants_nonneg C a R L Lnext V ha hR hL hN hV n
  have hB : normalizedFrobenius
      (nativeAMPField C α f A H t z n-nativeOracleField Θ Ω A H t w n) ≤
      nativeCouplingFieldConstant C a R L V n*(δ+ε) := by
    apply (normalizedFrobenius_sub_triangle _ (nativeAMPField C α f A H t w n) _).trans
    have hr := nativeAMPField_oracle_residual_bound C α f Θ Ω A H t w n
    have hr' : normalizedFrobenius
        (nativeAMPField C α f A H t w n-nativeOracleField Θ Ω A H t w n) ≤ 2*R*ε := by
      apply hr.trans
      calc
        _ ≤ R*ε+R*ε := add_le_add
          (mul_le_mul (hA n) (hres n).1 (norm_nonneg _) hR)
          (mul_le_mul (hw n).1 (hres n).2.2 (norm_nonneg _) hR)
        _ = _ := by ring
    exact (add_le_add
      (nativeAMPField_difference C α a R δ hα hR hδ f A H t z w L V hf hz hw hA hzw hH n)
      hr').trans (nonneg_split_error_bound _ (2*R) δ ε hF0 (by positivity) hδ hε)
  have hK : ‖(nativeEmpiricalCovariance C α hα0 z.current n).val-(K t n).val‖ ≤
      nativeCouplingCovarianceConstant C a R n*(δ+ε) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (nativeModeCovarianceMap C α n (fun m => nativeOverlap (w.current m) (w.current m))) _).trans
    have hd := nativeModeCovarianceMap_ball_difference C α a R δ hα hR hδ
      z.current w.current z.current w.current
      (fun m => (hz m).2.1) (fun m => (hw m).2.1)
      (fun m => (hz m).2.1) (fun m => (hw m).2.1)
      (fun m => (hzw m).2.1) (fun m => (hzw m).2.1) n
    apply (add_le_add hd (hres n).2.1).trans
    simpa only [one_mul] using nonneg_split_error_bound
      (nativeCoreLipschitz C a R n*(2*R)) 1 δ ε
      (mul_nonneg hK0 (by positivity)) (by norm_num) hδ hε
  have hX : normalizedFrobenius
      (nativeDenoiseArray (f n t) (nativeAMPField C α f A H t z n)
        (nativeEmpiricalCovariance C α hα0 z.current n)-
      nativeDenoiseArray (f n t) (nativeOracleField Θ Ω A H t w n) (K t n)) ≤
      nativeCouplingIterateConstant C a R L Lnext V n*(δ+ε) := by
    have hSK : ‖(nativeEmpiricalCovariance C α hα0 z.current n).val‖ ≤
        nativeCovarianceRadius C a R n+R :=
      (nativeModeCovarianceMap_ball_bound C α a R hα hR z.current z.current
        (fun m => (hz m).2.1) (fun m => (hz m).2.1) n).trans (le_add_of_nonneg_right hR)
    have hTK : ‖(K t n).val‖ ≤ nativeCovarianceRadius C a R n+R :=
      (hw' n).2.2.2.trans (le_add_of_nonneg_left (nativeCovarianceRadius_nonneg C a R ha n))
    apply (nativeDenoiseArray_difference (hnext n)
      (nativeAMPField C α f A H t z n) (nativeOracleField Θ Ω A H t w n)
      (nativeEmpiricalCovariance C α hα0 z.current n) (K t n) hSK hTK).trans
    calc
      _ ≤ Lnext n*(nativeCouplingFieldConstant C a R L V n*(δ+ε)) +
          2*Lnext n*(nativeCouplingCovarianceConstant C a R n*(δ+ε))*(1+R) :=
        add_le_add (mul_le_mul_of_nonneg_left hB (hN n))
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hK (mul_nonneg (by norm_num) (hN n)))
            (add_le_add_left (hw' n).2.2.1 1)
            (add_nonneg (by norm_num) (normalizedFrobenius_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (hN n)) (mul_nonneg hnonneg.2.1 hs)))
      _ = _ := by unfold nativeCouplingIterateConstant; ring
  refine ⟨?_,?_,?_,?_⟩
  · exact (hzw n).2.1.trans ((le_add_of_nonneg_right hε).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hconst.1 hs))
  · exact hX.trans (mul_le_mul_of_nonneg_right (hconst.2 n).2.2 hs)
  · exact hB.trans (mul_le_mul_of_nonneg_right (hconst.2 n).1 hs)
  · exact hK.trans (mul_le_mul_of_nonneg_right (hconst.2 n).2.1 hs)

end Step
end AmpLean
