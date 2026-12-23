import AmpLean.NativeOraclePathCoupling

/-! Probability bounds for the concrete native/oracle comparison. The
localization and oracle coefficient residual hypotheses are explicit;
no convergence of coefficients on the empirical path is assumed. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3200000
universe u

section Localization
variable {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] [∀ n, Fintype (I n)]

def NativeOracleCouplingBound
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) (T : ℕ) (R : ℝ) : Prop :=
  (∀ n, normalizedFrobenius (A n) ≤ R) ∧
    (∀ t ≤ T, NativeAMPStateBound (nativeAMPPath C α hα0 f A X₀ H t) R) ∧
    (∀ t ≤ T, NativeAMPStateBound (nativeOraclePath f Θ Ω K A X₀ H t) R)

theorem NativeOracleCouplingBound.mono
    {C : ((n : S) → P n) → ℝ} {α : S → ℝ} {hα0 : ∀ n, 0 ≤ α n}
    {f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n)}
    {Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n)}
    {K : ℕ → (n : S) → NativeCovariance (P n)}
    {A X₀ : NativeArrays I P} {H : NativeArrays I P → NativeArrays I P} {T : ℕ} {R R' : ℝ}
    (h : NativeOracleCouplingBound C α hα0 f Θ Ω K A X₀ H T R) (hR : R ≤ R') :
    NativeOracleCouplingBound C α hα0 f Θ Ω K A X₀ H T R' :=
  ⟨fun n => (h.1 n).trans hR, fun t ht => (h.2.1 t ht).mono hR,
    fun t ht => (h.2.2 t ht).mono hR⟩

end Localization

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField nativeAMPPath nativeOraclePath

theorem nativeAMPPath_oracle_gaussian_tail
    {Sample S : Type*} {I : S → Type u} {P : S → Type*}
    [MeasurableSpace Sample] [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : Measure Sample) [IsProbabilityMeasure μ]
    (C : ((n : S) → P n) → ℝ) (ν a Z R ε : ℝ) (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hα : ∀ n, |nativeFiniteScale (I := I) ν n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeSpectralRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : Sample → NativeArrays I P) (G : Sample → ((n : S) → I n) → ℝ)
    (hG : Measurable G) (hlaw : μ.map G = standardGaussianVector ((n : S) → I n))
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z) :
    μ.real {ω | ∃ t ≤ T, ¬ NativeAMPStateError
      (nativeAMPPath C (nativeFiniteScale (I := I) ν) (nativeFiniteScale_nonneg ν hν)
        f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t)
      (nativeOraclePath f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t)
      (nativeCouplingFactor (nativeOracleCouplingRate C a R f
        (fun n => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1))) T*ε)} ≤
      μ.real {ω | ¬ NativeOracleCouplingBound C (nativeFiniteScale (I := I) ν)
        (nativeFiniteScale_nonneg ν hν) f Θ Ω K (A ω) (X₀ ω)
        (nativeModeGaussianField C ν (G ω)) T R} + nativeModeTensorFailureBound (I := I) +
      μ.real {ω | ∃ t < T, ¬ NativeOracleCoefficientResidual C (nativeFiniteScale (I := I) ν)
        f Θ Ω K (A ω) t
        (nativeOraclePath f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t) ε} := by
  classical
  let B := {ω | ¬ NativeOracleCouplingBound C (nativeFiniteScale (I := I) ν)
    (nativeFiniteScale_nonneg ν hν) f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) T R}
  let N := {ω | ¬ NativeModeTensorGood (G ω)}
  let D := {ω | ∃ t < T, ¬ NativeOracleCoefficientResidual C (nativeFiniteScale (I := I) ν)
    f Θ Ω K (A ω) t (nativeOraclePath f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t) ε}
  apply (measureReal_mono (μ := μ) (show _ ⊆ (B ∪ N) ∪ D from ?_)).trans
  · exact (measureReal_union_le _ _).trans ((add_le_add_right (measureReal_union_le _ _) _).trans
      (add_le_add_right (add_le_add_left (nativeModeTensorGood_tail μ G hG hlaw) _) _))
  rintro ω ⟨t,ht,hbad⟩
  by_cases hb : NativeOracleCouplingBound C (nativeFiniteScale (I := I) ν)
      (nativeFiniteScale_nonneg ν hν) f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) T R
  · by_cases hn : NativeModeTensorGood (G ω)
    · by_cases hd : ∀ t < T, NativeOracleCoefficientResidual C (nativeFiniteScale (I := I) ν)
        f Θ Ω K (A ω) t (nativeOraclePath f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t) ε
      · exact False.elim (hbad (nativeAMPPath_oracle_gaussian_difference C ν a Z R ε hν ha hZ hR hε
          hα f T hf Θ Ω K (A ω) (X₀ ω) (G ω) hn hscale hb.1 hb.2.1 hb.2.2 hd t ht))
      · right
        simpa only [D, Set.mem_setOf_eq, not_forall, exists_prop] using hd
    · exact Or.inl (Or.inr hn)
  · exact Or.inl (Or.inl hb)

/-- Conditional transfer for the constructed paths. `NativeOracleJointLocalization`
gives joint path localization and `NativeOracleConsistency` derives the vanishing
oracle coefficient residuals from the oracle row law and moment identities. -/
theorem nativeAMPPath_oracle_coupling_limit
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type u} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (a Z : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hα : ∀ k n, |nativeFiniteScale (I := I k) (ν k) n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeSpectralRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((n : S) → I k n) → ℝ)
    (hG : ∀ k, Measurable (G k))
    (hlaw : ∀ k, (μ k).map (G k) = standardGaussianVector ((n : S) → I k n))
    (hscale : ∀ k n, nativeGaussianFieldThreshold (I₀ := I k n)
      (I := fun m : {m : S // m ≠ n} => I k m) (nativeModeCore C n) (ν k) ≤ Z)
    (hdim : ∀ n, Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop)
    (hloc : ∀ η > 0, ∃ R ≥ 0, ∀ᶠ k in atTop,
      (μ k).real {ω | ¬ NativeOracleCouplingBound C (nativeFiniteScale (I := I k) (ν k))
        (nativeFiniteScale_nonneg (ν k) (hν k)) f Θ Ω K (A k ω) (X₀ k ω)
        (nativeModeGaussianField C (ν k) (G k ω)) T R} ≤ η)
    (hres : ∀ ε > 0, Tendsto (fun k => (μ k).real {ω | ∃ t < T,
      ¬ NativeOracleCoefficientResidual C (nativeFiniteScale (I := I k) (ν k)) f Θ Ω K (A k ω) t
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t) ε})
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun k => (μ k).real {ω | ∃ t ≤ T, ¬ NativeAMPStateError
      (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k)) (nativeFiniteScale_nonneg (ν k) (hν k))
        f (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t)
      (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t) ε})
      atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun k => hb.trans_le measureReal_nonneg)
  · intro b hb
    obtain ⟨R,hR,hl⟩ := hloc (b/3) (by positivity)
    let V := fun n : S => Z*Fintype.card {m : S // m ≠ n}*R^(Fintype.card {m : S // m ≠ n}-1)
    let c := nativeOracleCouplingRate C a R f V
    let F := nativeCouplingFactor c T
    have hV : ∀ n, 0 ≤ V n := fun n =>
      mul_nonneg (mul_nonneg hZ (Nat.cast_nonneg _)) (pow_nonneg hR _)
    have hF : 0 ≤ F := nativeCouplingFactor_nonneg c
      (fun t => (by norm_num : (0 : ℝ) ≤ 1).trans
        (nativeOracleCouplingRate_one_le C a R f V ha hR hV t)) T
    let r := ε/(F+1)
    have hr : 0 < r := div_pos hε (by linarith)
    have hFr : F*r ≤ ε := by
      dsimp only [r]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by linarith : 0 < F+1)).2
      nlinarith
    have hn := (nativeModeTensorFailureBound_tendsto hdim).eventually
      (gt_mem_nhds (show (0 : ℝ) < b/3 by positivity))
    have hd := (hres r hr).eventually (gt_mem_nhds (show (0 : ℝ) < b/3 by positivity))
    filter_upwards [hl,hn,hd] with k hlk hnk hdk
    have ht := nativeAMPPath_oracle_gaussian_tail (μ k) C (ν k) a Z R r (hν k)
      ha hZ hR hr.le (hα k) f T hf Θ Ω K (A k) (X₀ k) (G k) (hG k) (hlaw k) (hscale k)
    have hsub : {ω | ∃ t ≤ T, ¬ NativeAMPStateError
        (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k)) (nativeFiniteScale_nonneg (ν k) (hν k))
          f (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t) ε} ⊆
      {ω | ∃ t ≤ T, ¬ NativeAMPStateError
        (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k)) (nativeFiniteScale_nonneg (ν k) (hν k))
          f (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t)
        (nativeOraclePath f Θ Ω K (A k ω) (X₀ k ω) (nativeModeGaussianField C (ν k) (G k ω)) t) (F*r)} := by
      rintro ω ⟨t,ht,hbad⟩
      exact ⟨t,ht,fun h => hbad (h.mono hFr)⟩
    have h := (measureReal_mono (μ := μ k) hsub).trans ht
    linarith

end AmpLean
