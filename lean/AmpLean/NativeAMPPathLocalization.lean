import AmpLean.NativeAMPPathBounds
import AmpLean.NativeModeFieldEvent
import AmpLean.NativeInitialization

/-! Actual empirical AMP localization from original W2 initialization and
one common Gaussian tensor event. The local radii are uniform in row counts;
empirical covariance and Onsager coefficients are computed along the path. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 2800000
universe u

attribute [local irreducible] coreCovarianceMap nativeModeCovarianceMap
  coreReactionMap nativeModeReactionMap nativeAMPReaction nativeAMPField
  nativeDenoiseArray nativeAverageJacobian nativeAMPPath nativeModeGaussianField

theorem nativeAMPPath_gaussian_tail
    {Ω S : Type*} {I : S → Type u} {P : S → Type*}
    [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ((n : S) → P n) → ℝ) (ν : ℝ) (hν : 0 ≤ ν)
    (a Z E : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hα : ∀ n, |nativeFiniteScale (I := I) ν n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeRowMapRegular (f n t))
    (A X₀ : Ω → NativeArrays I P) (G : Ω → ((n : S) → I n) → ℝ)
    (hG : Measurable G) (hlaw : μ.map G = standardGaussianVector ((n : S) → I n))
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z) :
    μ.real {ω | ∃ t ≤ T, ¬ NativeAMPStateBound
      (nativeAMPPath C (nativeFiniteScale (I := I) ν) (nativeFiniteScale_nonneg ν hν)
        f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t)
      (nativeAMPPathRadius C a Z f E t)} ≤
      μ.real {ω | ∃ n, E < normalizedFrobenius (A ω n) ∨
        E < normalizedFrobenius (X₀ ω n)} + nativeModeTensorFailureBound (I := I) := by
  let B := {ω | ∃ n, E < normalizedFrobenius (A ω n) ∨ E < normalizedFrobenius (X₀ ω n)}
  let N := {ω | ¬ NativeModeTensorGood (G ω)}
  have hsub : {ω | ∃ t ≤ T, ¬ NativeAMPStateBound
      (nativeAMPPath C (nativeFiniteScale (I := I) ν) (nativeFiniteScale_nonneg ν hν)
        f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)) t)
      (nativeAMPPathRadius C a Z f E t)} ⊆ B ∪ N := by
    rintro ω ⟨t,ht,hbad⟩
    by_contra hn
    have hB : ω ∉ B := (not_or.mp hn).1
    have hgood : NativeModeTensorGood (G ω) := by
      simpa only [N, Set.mem_setOf_eq, not_not] using (not_or.mp hn).2
    have hA (n : S) : normalizedFrobenius (A ω n) ≤ E := by
      by_contra h
      exact hB ⟨n,Or.inl (lt_of_not_ge h)⟩
    have hX (n : S) : normalizedFrobenius (X₀ ω n) ≤ E := by
      by_contra h
      exact hB ⟨n,Or.inr (lt_of_not_ge h)⟩
    exact hbad (nativeAMPPath_radius_bound C (nativeFiniteScale (I := I) ν)
      (nativeFiniteScale_nonneg ν hν) a Z E ha hZ hE hα f T hf (A ω) (X₀ ω)
      (nativeModeGaussianField C ν (G ω)) hA hX
      (nativeModeGaussianField_good_bound C ν Z (G ω) hgood hscale) t ht)
  calc
    _ ≤ μ.real (B ∪ N) := measureReal_mono hsub
    _ ≤ μ.real B + μ.real N := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left (nativeModeTensorGood_tail μ G hG hlaw) _

/-- Uniform control of the whole fixed-horizon native state, including the
saved covariance inputs, from W2 convergence of planted-initial row pairs. -/
theorem nativeAMPPath_wasserstein_tight
    {Ω : ℕ → Type*} {S : Type*} {I : ℕ → S → Type u} {P : S → Type*}
    [∀ k, MeasurableSpace (Ω k)] [Fintype S] [DecidableEq S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (C : ((n : S) → P n) → ℝ) (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (a Z : ℝ) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hα : ∀ k n, |nativeFiniteScale (I := I k) (ν k) n| ≤ a)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (T : ℕ) (hf : ∀ n t, t < T → NativeSpectralRowMapRegular (f n t))
    (A X₀ : (k : ℕ) → Ω k → NativeArrays (I k) P)
    (G : (k : ℕ) → Ω k → ((n : S) → I k n) → ℝ)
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
      (μ k).real {ω | ∃ t ≤ T, ¬ NativeAMPStateBound
        (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
          (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
          (nativeModeGaussianField C (ν k) (G k ω)) t) R} ≤ ε := by
  intro ε hε
  obtain ⟨E,hE,hstat⟩ := nativeInitialization_wasserstein_tight μ A X₀ η hinit
    (ε/2) (by positivity)
  let R := ∑ t : Fin (T+1), nativeAMPPathRadius C a Z f E t
  have hR : 0 ≤ R := Finset.sum_nonneg (fun t _ =>
    nativeAMPPathRadius_nonneg C a Z f ha hZ E hE t)
  have hdom (t : ℕ) (ht : t ≤ T) : nativeAMPPathRadius C a Z f E t ≤ R := by
    exact Finset.single_le_sum (f := fun s : Fin (T+1) => nativeAMPPathRadius C a Z f E s)
      (fun s _ =>
      nativeAMPPathRadius_nonneg C a Z f ha hZ E hE s)
      (Finset.mem_univ (⟨t,by omega⟩ : Fin (T+1)))
  refine ⟨R,hR,?_⟩
  have hsmall := (nativeModeTensorFailureBound_tendsto hdim).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))
  filter_upwards [hstat,hsmall] with k hk hnk
  have htail := nativeAMPPath_gaussian_tail (μ k) C (ν k) (hν k)
    a Z E ha hZ hE (hα k) f T (fun n t ht => (hf n t ht).to_frobenius)
    (A k) (X₀ k) (G k) (hG k) (hlaw k) (hscale k)
  have hsub : {ω | ∃ t ≤ T, ¬ NativeAMPStateBound
        (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
          (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
          (nativeModeGaussianField C (ν k) (G k ω)) t) R} ⊆
      {ω | ∃ t ≤ T, ¬ NativeAMPStateBound
        (nativeAMPPath C (nativeFiniteScale (I := I k) (ν k))
          (nativeFiniteScale_nonneg (ν k) (hν k)) f (A k ω) (X₀ k ω)
          (nativeModeGaussianField C (ν k) (G k ω)) t)
        (nativeAMPPathRadius C a Z f E t)} := by
    rintro ω ⟨t,ht,hbad⟩
    exact ⟨t,ht,fun h => hbad (h.mono (hdom t ht))⟩
  have h := (measureReal_mono (μ := μ k) hsub).trans htail
  linarith

end AmpLean
