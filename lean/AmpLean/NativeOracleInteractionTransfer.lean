import AmpLean.NativeScaledOracleGaussian
import AmpLean.NativeInitialization
import AmpLean.NativeTrajectoryTransfer

/-! Fixed/finite interaction transfer from the original W2 initialization
and a common Gaussian tensor. The deterministic scale c_k tends to one;
only its eventual bound is used. Localization and the error recurrence
are derived from the two actual oracle paths, without oracle SE as input. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3600000
universe u

section Transfer
variable {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type u} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)] [∀ n, Fintype (P n)]

attribute [local irreducible] nativeOraclePath nativeModeGaussianField nativeOracleScaleJointRadius
  nativeCouplingFactor nativeOracleScaleRate nativeTrajectoryRow nativeJoinedInitialization

theorem nativeOraclePath_interaction_coupling_limit
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (ν c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 1)) (Z : ℝ) (hZ : 0 ≤ Z)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : S) → I k n) → ℝ)
    (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : S) → I k n))
    (hscale : ∀ k n, nativeGaussianFieldThreshold (I₀ := I k n)
      (I := fun m : {m : S // m ≠ n} => I k m) (nativeModeCore C n) (ν k) ≤ Z)
    (hdim : ∀ n, Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop)
    (η : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow
        (nativeJoinedInitialization (A k ω n) (X₀ k ω n)) i)) (η n)) 0) :
    ∀ ε > 0, Tendsto (fun k => (μ k).real {ω | ∃ t ≤ T, ¬ NativeAMPStateError
      (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t)
      (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω)
        (nativeScaledOperator (c k) (nativeModeGaussianField C (ν k) (G k ω))) t) ε})
      atTop (𝓝 0) := by
  have habs : Tendsto (fun k => |c k|) atTop (𝓝 1) := by simpa using hc.abs
  have hcb : ∀ᶠ k in atTop, |c k| ≤ 2 :=
    ((habs.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono (fun _ h => h.le))
  have hdelta : Tendsto (fun k => |1-c k|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hc).abs
  intro ε hε
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun _ => hb.trans_le measureReal_nonneg)
  · intro b hb
    obtain ⟨E,hE,hstat⟩ := nativeInitialization_wasserstein_tight μ A X₀ η hinit
      (b/2) (by positivity)
    let R := nativeOracleScaleJointRadius f Θ Ω K Z E 2 T
    have hrad := nativeOracleScaleJointRadius_bounds f Θ Ω K Z E 2 hZ hE (by norm_num) T
    have hR : 0 ≤ R := hE.trans hrad.1
    let V := fun n : S => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1)
    let B := fun n : S => Z*R^Fintype.card {m : S // m ≠ n}
    let F := nativeCouplingFactor (nativeOracleScaleRate f Ω K V B) T
    have hsmall : ∀ᶠ k in atTop, F*|1-c k| < ε := by
      have hzero : Tendsto (fun k => F*|1-c k|) atTop (𝓝 0) := by
        simpa only [mul_zero] using hdelta.const_mul F
      exact hzero.eventually (gt_mem_nhds hε)
    have hnoise := (nativeModeTensorFailureBound_tendsto hdim).eventually
      (gt_mem_nhds (show (0 : ℝ) < b/2 by positivity))
    filter_upwards [hcb,hstat,hsmall,hnoise] with k hck hsk hfk hnk
    let Binit := {ω : Sample k | ∃ n, E < normalizedFrobenius (A k ω n) ∨
      E < normalizedFrobenius (X₀ k ω n)}
    let N := {ω : Sample k | ¬ NativeModeTensorGood (G k ω)}
    have hsub : {ω | ∃ t ≤ T, ¬ NativeAMPStateError
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω)
          (nativeScaledOperator (c k) (nativeModeGaussianField C (ν k) (G k ω))) t) ε} ⊆ Binit ∪ N := by
      rintro ω ⟨t,ht,hbad⟩
      by_cases hi : ω ∈ Binit
      · exact Or.inl hi
      by_cases hg : NativeModeTensorGood (G k ω)
      swap
      · exact Or.inr hg
      exfalso
      have hA (n : S) : normalizedFrobenius (A k ω n) ≤ E := by
        by_contra h
        exact hi ⟨n,Or.inl (lt_of_not_ge h)⟩
      have hX (n : S) : normalizedFrobenius (X₀ k ω n) ≤ E := by
        by_contra h
        exact hi ⟨n,Or.inr (lt_of_not_ge h)⟩
      have hpaths := nativeOracleScaledPath_gaussian_radius C (ν k) (c k) Z E 2
        hZ hE (by norm_num) hck f T hf Θ Ω K (A k ω) (X₀ k ω) (G k ω) hg (hscale k) hA hX
      have he := nativeOraclePath_scaled_gaussian_difference C (ν k) (c k) Z R hZ hR f T hf
        Θ Ω K (A k ω) (X₀ k ω) (G k ω) hg (hscale k)
        (fun t ht => (hpaths t ht).1) (fun t ht => (hpaths t ht).2) t ht
      exact hbad (he.mono hfk.le)
    have hp := (measureReal_mono (μ := μ k) hsub).trans ((measureReal_union_le Binit N).trans
      (add_le_add_left (nativeModeTensorGood_tail (μ k) (G k) (hG k) (hlaw k)) _))
    linarith

theorem nativeOracle_interaction_wasserstein_transfer
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (ν c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 1)) (Z : ℝ) (hZ : 0 ≤ Z)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : S) → I k n) → ℝ)
    (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : S) → I k n))
    (hscale : ∀ k n, nativeGaussianFieldThreshold (I₀ := I k n)
      (I := fun m : {m : S // m ≠ n} => I k m) (nativeModeCore C n) (ν k) ≤ Z)
    (hdim : ∀ n, Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop)
    (η : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow
        (nativeJoinedInitialization (A k ω n) (X₀ k ω n)) i)) (η n)) 0)
    (ρ : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)))
    (hrow : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω)
          (nativeScaledOperator (c k) (nativeModeGaussianField C (ν k) (G k ω)))) n T)) (ρ n)) 0) :
    ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)))
        n T)) (ρ n)) 0 := by
  exact nativeTrajectory_wasserstein_transfer μ A _ _ T
    (nativeOraclePath_interaction_coupling_limit μ C ν c hc Z hZ f T hf Θ Ω K A X₀ G
      hG hlaw hscale hdim η hinit) ρ hrow

end Transfer
end AmpLean
