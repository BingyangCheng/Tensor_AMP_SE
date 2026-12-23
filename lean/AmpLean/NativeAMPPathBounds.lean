import AmpLean.NativeAMPStepBounds
import AmpLean.NativeOriginalRegularity

/-! Dimension-independent radii for the empirical AMP path, obtained by
induction from local PSD row-map regularity. The radii depend on the fixed
core/channels, the horizon, initialization bound, interaction bound and
uniform field constant, not on the ambient row counts. -/

namespace AmpLean
set_option maxHeartbeats 2800000

section Constants
variable {P : Type*} [Fintype P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)

noncomputable def nativeLocalRowConstant (R : ℝ) : ℝ := by
  classical
  exact if h : ∃ L, NativeRowMapBounds f (max R 0) L then Classical.choose h else 0

theorem nativeLocalRowConstant_nonneg (R : ℝ) :
    0 ≤ nativeLocalRowConstant f R := by
  unfold nativeLocalRowConstant
  split_ifs with h
  · exact (Classical.choose_spec h).constant_nonneg
  · exact le_rfl

theorem nativeLocalRowConstant_bounds (hf : NativeRowMapRegular f) (R : ℝ) (hR : 0 ≤ R) :
    NativeRowMapBounds f R (nativeLocalRowConstant f R) := by
  have hex := hf (max R 0) (le_max_right _ _)
  unfold nativeLocalRowConstant
  rw [dif_pos hex]
  simpa only [max_eq_left hR] using Classical.choose_spec hex

end Constants

section Radius
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (a Z : ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))

noncomputable def nativePreviousRowConstant (t : ℕ) (R : ℝ) (n : S) : ℝ :=
  nativeLocalRowConstant (f n (t-1)) R

noncomputable def nativeNextRowConstant (t : ℕ) (R : ℝ) (n : S) : ℝ :=
  nativeLocalRowConstant (f n t) (nativeCovarianceRadius C a R n)

noncomputable def nativeStepRadiusTerm (t : ℕ) (R : ℝ) (n : S) : ℝ :=
  nativeCovarianceRadius C a R n +
    nativeFieldRadius C a R Z (nativePreviousRowConstant f t R) n +
    2*nativeNextRowConstant C a f t R n *
      (1+nativeFieldRadius C a R Z (nativePreviousRowConstant f t R) n)

noncomputable def nativeAMPPathRadius (E : ℝ) : ℕ → ℝ
  | 0 => E
  | t+1 => let R := nativeAMPPathRadius E t
           R + ∑ n, nativeStepRadiusTerm C a Z f t R n

theorem nativeStepRadiusTerm_nonneg
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (t : ℕ) (R : ℝ) (hR : 0 ≤ R) (n : S) :
    0 ≤ nativeStepRadiusTerm C a Z f t R n := by
  have hK := nativeCovarianceRadius_nonneg C a R ha n
  have hL (m : S) : 0 ≤ nativePreviousRowConstant f t R m :=
    nativeLocalRowConstant_nonneg _ _
  have hB := nativeFieldRadius_nonneg C a R Z _ ha hR hZ hL n
  have hN : 0 ≤ nativeNextRowConstant C a f t R n :=
    nativeLocalRowConstant_nonneg _ _
  unfold nativeStepRadiusTerm
  positivity

theorem nativeAMPPathRadius_nonneg
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (E : ℝ) (hE : 0 ≤ E) (t : ℕ) :
    0 ≤ nativeAMPPathRadius C a Z f E t := by
  induction t with
  | zero => exact hE
  | succ t ih =>
    exact add_nonneg ih (Finset.sum_nonneg (fun n _ =>
      nativeStepRadiusTerm_nonneg C a Z f ha hZ t _ ih n))

theorem nativeAMPPathRadius_ge_initial
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (E : ℝ) (hE : 0 ≤ E) (t : ℕ) :
    E ≤ nativeAMPPathRadius C a Z f E t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact ih.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun n _ =>
      nativeStepRadiusTerm_nonneg C a Z f ha hZ t _
        (nativeAMPPathRadius_nonneg C a Z f ha hZ E hE t) n)))

end Radius

section Path
attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian
variable {S : Type*} {P I : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]

omit [Fintype S] [DecidableEq S] [∀ n, DecidableEq (P n)] [∀ n, Nonempty (I n)] in
theorem nativeAMPInitial_bound (X : NativeArrays I P) (E : ℝ)
    (hE : 0 ≤ E) (hX : ∀ n, normalizedFrobenius (X n) ≤ E) :
    NativeAMPStateBound (nativeAMPInitial X) E := by
  intro n
  have hz : normalizedFrobenius (0 : I n → P n → ℝ) = 0 := by
    have hm : matrixEuclidean (0 : I n → P n → ℝ) = 0 := by ext ip; rfl
    simp only [normalizedFrobenius, hm, norm_zero, mul_zero]
  refine ⟨hz.le.trans hE, hX n, hz.le.trans hE, ?_⟩
  change ‖(0 : EuclideanSpace ℝ (P n × P n))‖ ≤ E
  simpa only [norm_zero] using hE

theorem nativeAMPPath_radius_bound
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (a Z E : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hα : ∀ n, |α n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (hA : ∀ n, normalizedFrobenius (A n) ≤ E)
    (hX : ∀ n, normalizedFrobenius (X₀ n) ≤ E)
    (hH : ∀ R ≥ 0, ∀ X : NativeArrays I P,
      (∀ n, normalizedFrobenius (X n) ≤ R) → ∀ n,
      normalizedFrobenius (H X n) ≤ Z*R^Fintype.card {m : S // m ≠ n})
    (t : ℕ) (ht : t ≤ T) :
    NativeAMPStateBound (nativeAMPPath C α hα0 f A X₀ H t)
      (nativeAMPPathRadius C a Z f E t) := by
  induction t with
  | zero => exact nativeAMPInitial_bound X₀ E hE hX
  | succ t ih =>
    have htT : t < T := by omega
    let R := nativeAMPPathRadius C a Z f E t
    let z := nativeAMPPath C α hα0 f A X₀ H t
    let L := nativePreviousRowConstant f t R
    let Lnext := nativeNextRowConstant C a f t R
    have hR : 0 ≤ R := nativeAMPPathRadius_nonneg C a Z f ha hZ E hE t
    have hER : E ≤ R := nativeAMPPathRadius_ge_initial C a Z f ha hZ E hE t
    have hz : NativeAMPStateBound z R := ih (by omega)
    have hp (n : S) : NativeRowMapBounds (f n (t-1)) R (L n) :=
      nativeLocalRowConstant_bounds _ (hf n (t-1) (by omega)) R hR
    have hn (n : S) : NativeRowMapBounds (f n t) (nativeCovarianceRadius C a R n) (Lnext n) :=
      nativeLocalRowConstant_bounds _ (hf n t htT) _ (nativeCovarianceRadius_nonneg C a R ha n)
    have hL (n : S) : 0 ≤ L n := (hp n).constant_nonneg
    have hb := nativeAMPStep_joint_bound C α hα0 a R Z hα hR f A H t z L Lnext hp hn hz
      (fun n => (hA n).trans hER) (hH R hR z.current (fun n => (hz n).2.1))
    have hterms (n : S) : 0 ≤ nativeStepRadiusTerm C a Z f t R n :=
      nativeStepRadiusTerm_nonneg C a Z f ha hZ t R hR n
    have hsum : 0 ≤ ∑ n, nativeStepRadiusTerm C a Z f t R n :=
      Finset.sum_nonneg (fun n _ => hterms n)
    intro n
    have hsingle : nativeStepRadiusTerm C a Z f t R n ≤
        ∑ m, nativeStepRadiusTerm C a Z f t R m :=
      Finset.single_le_sum (fun m _ => hterms m) (Finset.mem_univ n)
    have hK0 := nativeCovarianceRadius_nonneg C a R ha n
    have hB0 := nativeFieldRadius_nonneg C a R Z L ha hR hZ hL n
    have hN0 : 0 ≤ 2*Lnext n*(1+nativeFieldRadius C a R Z L n) := by
      have := (hn n).constant_nonneg
      positivity
    change nativeCovarianceRadius C a R n + nativeFieldRadius C a R Z L n +
      2*Lnext n*(1+nativeFieldRadius C a R Z L n) ≤ _ at hsingle
    rcases hb n with ⟨hK, hJ, hO, hB, hN⟩
    change normalizedFrobenius (z.current n) ≤ R + _ ∧
      normalizedFrobenius ((nativeAMPStep C α hα0 f A H t z).current n) ≤ R + _ ∧
      normalizedFrobenius ((nativeAMPStep C α hα0 f A H t z).previousField n) ≤ R + _ ∧
      ‖((nativeAMPStep C α hα0 f A H t z).previousCovariance n).val‖ ≤ R + _
    exact ⟨(hz n).2.1.trans (le_add_of_nonneg_right hsum),
      hN.trans (by linarith), hB.trans (by linarith), hK.trans (by linarith)⟩

end Path
end AmpLean
