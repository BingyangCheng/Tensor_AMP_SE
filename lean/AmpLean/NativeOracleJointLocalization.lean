import AmpLean.NativeOraclePathBounds
import AmpLean.NativeOracleCouplingTail
import AmpLean.NativeAMPPathLocalization

/-! Joint localization of empirical AMP and the finite oracle from original
W2 initialization and the shared Gaussian tensor. Prescribed oracle
coefficients are fixed finite-dimensional arrays over the finite horizon. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 3200000
universe u

section Radius
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]

noncomputable def nativeOracleJointRadius
    (C : ((n : S) → P n) → ℝ) (a Z E : ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (T : ℕ) : ℝ :=
  E+∑ t : Fin (T+1), (nativeAMPPathRadius C a Z f E t+nativeOraclePathRadius f Θ Ω K Z E t)

theorem nativeOracleJointRadius_bounds
    (C : ((n : S) → P n) → ℝ) (a Z E : ℝ)
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (T : ℕ) :
    E ≤ nativeOracleJointRadius C a Z E f Θ Ω K T ∧ ∀ t ≤ T,
      nativeAMPPathRadius C a Z f E t ≤ nativeOracleJointRadius C a Z E f Θ Ω K T ∧
      nativeOraclePathRadius f Θ Ω K Z E t ≤ nativeOracleJointRadius C a Z E f Θ Ω K T := by
  have hp := nativeAMPPathRadius_nonneg C a Z f ha hZ E hE
  have ho := nativeOraclePathRadius_nonneg f Θ Ω K Z E hZ hE
  have hs : 0 ≤ ∑ t : Fin (T+1),
      (nativeAMPPathRadius C a Z f E t+nativeOraclePathRadius f Θ Ω K Z E t) :=
    Finset.sum_nonneg (fun t _ => add_nonneg (hp t) (ho t))
  refine ⟨le_add_of_nonneg_right hs,?_⟩
  intro t ht
  have hsingle := Finset.single_le_sum
    (f := fun s : Fin (T+1) => nativeAMPPathRadius C a Z f E s+nativeOraclePathRadius f Θ Ω K Z E s)
    (fun s _ => add_nonneg (hp s) (ho s)) (Finset.mem_univ (⟨t,by omega⟩ : Fin (T+1)))
  dsimp only at hsingle
  unfold nativeOracleJointRadius
  have hpt := hp t
  have hot := ho t
  constructor <;> linarith

end Radius

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeOracleField nativeAMPPath nativeOraclePath

theorem nativeOracleCouplingBound_gaussian_tail
    {Sample S : Type*} {I : S → Type u} {P : S → Type*}
    [MeasurableSpace Sample] [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : Measure Sample) [IsProbabilityMeasure μ]
    (C : ((n : S) → P n) → ℝ) (ν a Z E : ℝ) (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hα : ∀ n, |nativeFiniteScale (I := I) ν n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : Sample → NativeArrays I P) (G : Sample → ((n : S) → I n) → ℝ)
    (hG : Measurable G) (hlaw : μ.map G = standardGaussianVector ((n : S) → I n))
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z) :
    μ.real {ω | ¬ NativeOracleCouplingBound C (nativeFiniteScale (I := I) ν)
      (nativeFiniteScale_nonneg ν hν) f Θ Ω K (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) T
      (nativeOracleJointRadius C a Z E f Θ Ω K T)} ≤
      μ.real {ω | ∃ n, E < normalizedFrobenius (A ω n) ∨ E < normalizedFrobenius (X₀ ω n)} +
      nativeModeTensorFailureBound (I := I) := by
  let B := {ω | ∃ n, E < normalizedFrobenius (A ω n) ∨ E < normalizedFrobenius (X₀ ω n)}
  let N := {ω | ¬ NativeModeTensorGood (G ω)}
  apply (measureReal_mono (μ := μ) (show _ ⊆ B ∪ N from ?_)).trans
  · exact (measureReal_union_le _ _).trans (add_le_add_left (nativeModeTensorGood_tail μ G hG hlaw) _)
  intro ω hbad
  by_contra hn
  have hb : ω ∉ B := (not_or.mp hn).1
  have hg : NativeModeTensorGood (G ω) := by
    simpa only [N, Set.mem_setOf_eq, not_not] using (not_or.mp hn).2
  have hA (n : S) : normalizedFrobenius (A ω n) ≤ E := by
    by_contra h
    exact hb ⟨n,Or.inl (lt_of_not_ge h)⟩
  have hX (n : S) : normalizedFrobenius (X₀ ω n) ≤ E := by
    by_contra h
    exact hb ⟨n,Or.inr (lt_of_not_ge h)⟩
  have hrad := nativeOracleJointRadius_bounds C a Z E ha hZ hE f Θ Ω K T
  apply hbad
  refine ⟨fun n => (hA n).trans hrad.1,?_,?_⟩
  · intro t ht
    exact (nativeAMPPath_radius_bound C (nativeFiniteScale (I := I) ν) (nativeFiniteScale_nonneg ν hν)
      a Z E ha hZ hE hα f T hf (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) hA hX
      (nativeModeGaussianField_good_bound C ν Z (G ω) hg hscale) t ht).mono (hrad.2 t ht).1
  · intro t ht
    exact (nativeOraclePath_radius_bound f T hf Θ Ω K Z E hZ hE (A ω) (X₀ ω)
      (nativeModeGaussianField C ν (G ω)) hA hX
      (nativeModeGaussianField_good_bound C ν Z (G ω) hg hscale) t ht).mono (hrad.2 t ht).2

theorem nativeOracleCouplingBound_wasserstein_tight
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
    (η : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow
        (nativeJoinedInitialization (A k ω n) (X₀ k ω n)) i)) (η n)) 0) :
    ∀ ε > 0, ∃ R ≥ 0, ∀ᶠ k in atTop,
      (μ k).real {ω | ¬ NativeOracleCouplingBound C (nativeFiniteScale (I := I k) (ν k))
        (nativeFiniteScale_nonneg (ν k) (hν k)) f Θ Ω K (A k ω) (X₀ k ω)
        (nativeModeGaussianField C (ν k) (G k ω)) T R} ≤ ε := by
  intro ε hε
  obtain ⟨E,hE,hstat⟩ := nativeInitialization_wasserstein_tight μ A X₀ η hinit (ε/2) (by positivity)
  refine ⟨nativeOracleJointRadius C a Z E f Θ Ω K T,
    hE.trans (nativeOracleJointRadius_bounds C a Z E ha hZ hE f Θ Ω K T).1,?_⟩
  have hn := (nativeModeTensorFailureBound_tendsto hdim).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))
  filter_upwards [hstat,hn] with k hk hnk
  have h := nativeOracleCouplingBound_gaussian_tail (μ k) C (ν k) a Z E (hν k) ha hZ hE (hα k)
    f T (fun n t ht => (hf n t ht).to_frobenius) Θ Ω K (A k) (X₀ k) (G k) (hG k) (hlaw k) (hscale k)
  linarith

end AmpLean
