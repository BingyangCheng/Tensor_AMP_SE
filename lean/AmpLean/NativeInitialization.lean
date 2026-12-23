import AmpLean.NativeDenoiserArrays
import AmpLean.SourceStaticTightness

/-! Original W2 planted-initial row convergence controls the native
normalized row norms. No extra empirical moment tightness is assumed. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 2200000

theorem normalizedFrobenius_row_energy {I P : Type*} [Fintype I] [Fintype P]
    (X : I → P → ℝ) :
    (normalizedFrobenius X)^2 = finiteRowAverage (fun i => ‖nativeRow X i‖^2) := by
  rw [normalizedFrobenius, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    matrixEuclidean_row_energy]
  rfl

theorem nativeArray_wasserstein_energy_limit
    {Ω I : ℕ → Type*} {P : Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    [Fintype P]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsFiniteMeasure (μ k)]
    (X : (k : ℕ) → Ω k → I k → P → ℝ)
    (η : SecondMomentLaw (EuclideanSpace ℝ P))
    (hX : ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow (X k ω) i)) η) 0) :
    ProbabilityLimit μ (fun k ω => (normalizedFrobenius (X k ω))^2)
      (∫ x, ‖x‖^2 ∂η.measure) := by
  have h := (empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit μ _ η hX)
    (fun x => ‖x‖^2) 1 pseudoLipschitzTwo_norm_sq
  simpa only [normalizedFrobenius_row_energy] using h

noncomputable def nativeJoinedInitialization {I P : Type*}
    (A X : I → P → ℝ) : I → (P ⊕ P) → ℝ :=
  fun i => Sum.elim (A i) (X i)

theorem nativeJoinedInitialization_energy {I P : Type*} [Fintype I] [Fintype P]
    (A X : I → P → ℝ) :
    (normalizedFrobenius (nativeJoinedInitialization A X))^2 =
      (normalizedFrobenius A)^2 + (normalizedFrobenius X)^2 := by
  simp only [normalizedFrobenius_sq, Fintype.sum_sum_type, nativeJoinedInitialization,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, mul_add]

theorem nativeInitialization_wasserstein_tight
    {Ω : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Ω k)] [Fintype S]
    [∀ k n, Fintype (I k n)] [∀ k n, Nonempty (I k n)] [∀ n, Fintype (P n)]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsFiniteMeasure (μ k)]
    (A X : (k : ℕ) → Ω k → (n : S) → I k n → P n → ℝ)
    (η : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (P n ⊕ P n)))
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i => nativeRow
        (nativeJoinedInitialization (A k ω n) (X k ω n)) i)) (η n)) 0) :
    ∀ ε > 0, ∃ E ≥ 0, ∀ᶠ k in atTop,
      (μ k).real {ω | ∃ n, E < normalizedFrobenius (A k ω n) ∨
        E < normalizedFrobenius (X k ω n)} ≤ ε := by
  let Y := fun k ω n =>
    (normalizedFrobenius (nativeJoinedInitialization (A k ω n) (X k ω n)))^2
  let y := fun n => ∫ x, ‖x‖^2 ∂(η n).measure
  have hY : ProbabilityLimit μ Y y := probabilityLimit_pi μ Y y
    (fun n => nativeArray_wasserstein_energy_limit μ _ (η n) (hinit n))
  intro ε hε
  obtain ⟨R,hR,hprob⟩ := probabilityLimit_norm_tight μ Y y hY ε hε
  refine ⟨Real.sqrt R, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hprob] with k hk
  apply le_trans (measureReal_mono (μ := μ k) ?_) hk
  rintro ω ⟨n,hn⟩
  have hnorm : Y k ω n ≤ ‖Y k ω‖ := by
    have h := norm_le_pi_norm (Y k ω) n
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h
    exact h
  have henergy : Y k ω n =
      (normalizedFrobenius (A k ω n))^2 + (normalizedFrobenius (X k ω n))^2 :=
    nativeJoinedInitialization_energy _ _
  have hroot := Real.sq_sqrt hR
  change R < ‖Y k ω‖
  rcases hn with hA | hX
  · have hs : R < (normalizedFrobenius (A k ω n))^2 := by
      nlinarith [Real.sqrt_nonneg R, normalizedFrobenius_nonneg (A k ω n)]
    linarith [sq_nonneg (normalizedFrobenius (X k ω n))]
  · have hs : R < (normalizedFrobenius (X k ω n))^2 := by
      nlinarith [Real.sqrt_nonneg R, normalizedFrobenius_nonneg (X k ω n)]
    linarith [sq_nonneg (normalizedFrobenius (A k ω n))]

end AmpLean

