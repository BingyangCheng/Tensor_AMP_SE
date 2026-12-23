import AmpLean.NativeJacobianRowLimit
import AmpLean.ProbabilityPerturbation

/-! The average of the actual field derivative remains stable when the
covariance argument is random and converges to a fixed PSD matrix.
The covariance-ball bound is uniform in the field rows. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 1800000

attribute [local irreducible] nativeAverageJacobian nativeFieldJacobian

theorem nativeAverageJacobian_covariance_probability_difference
    {Sample I : ℕ → Type*} {P : Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k, Fintype (I k)]
    [∀ k, Nonempty (I k)] [Fintype P] [DecidableEq P]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (hf : NativeRowMapRegular f)
    (B : (k : ℕ) → Sample k → I k → P → ℝ)
    (S : (k : ℕ) → Sample k → NativeCovariance P) (K : NativeCovariance P)
    (hS : ProbabilityLimit μ (fun k ω => (S k ω).val) K.val) :
    ProbabilityLimit μ (fun k ω => dist
      (nativeAverageJacobian f (B k ω) (S k ω))
      (nativeAverageJacobian f (B k ω) K)) 0 := by
  let R : ℝ := ‖K.val‖+1
  obtain ⟨L,hL⟩ := hf R (by dsimp [R]; positivity)
  let c : ℝ := Real.sqrt (Fintype.card P : ℝ)*L
  have hd : ProbabilityLimit μ (fun k ω => ‖(S k ω).val-K.val‖) 0 := by
    simpa only [sub_self, norm_zero] using probabilityLimit_continuousAt μ _ K.val hS
      (fun x => ‖x-K.val‖) (by fun_prop)
  have hc : ProbabilityLimit μ (fun k ω => c*‖(S k ω).val-K.val‖) 0 :=
    probabilityLimit_zero_const_mul μ _ hd c
  let good : (k : ℕ) → Set (Sample k) :=
    fun k => {ω | dist (S k ω).val K.val < 1}
  have hbad : Tendsto (fun k => (μ k).real (good k)ᶜ) atTop (𝓝 0) := by
    simpa only [good, Set.compl_setOf, not_lt] using hS 1 (by norm_num)
  apply probabilityLimit_zero_of_local_bound μ _ _ good (fun _ _ => dist_nonneg) _ hc hbad
  intro k ω hg
  have hK : ‖K.val‖ ≤ R := by dsimp [R]; linarith
  have hSk : ‖(S k ω).val‖ ≤ R := by
    have ht : ‖(S k ω).val‖ ≤ ‖(S k ω).val-K.val‖+‖K.val‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((S k ω).val-K.val) K.val
    have hg' : ‖(S k ω).val-K.val‖ < 1 := by
      simpa only [good, Set.mem_setOf_eq, dist_eq_norm] using hg
    dsimp [R]
    linarith
  simpa only [dist_eq_norm, sub_self, normalizedFrobenius_zero, zero_add] using
    nativeAverageJacobian_difference hL (B k ω) (B k ω) (S k ω) K hSk hK

theorem nativeAverageJacobian_randomCovariance_limit
    {Sample I : ℕ → Type*} {P : Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k, Fintype (I k)]
    [∀ k, Nonempty (I k)] [Fintype P] [DecidableEq P]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (hf : NativeRowMapRegular f)
    (B : (k : ℕ) → Sample k → I k → P → ℝ)
    (S : (k : ℕ) → Sample k → NativeCovariance P) (K : NativeCovariance P)
    (hS : ProbabilityLimit μ (fun k ω => (S k ω).val) K.val)
    (J : EuclideanSpace ℝ (P × P))
    (hJ : ProbabilityLimit μ (fun k ω => nativeAverageJacobian f (B k ω) K) J) :
    ProbabilityLimit μ (fun k ω => nativeAverageJacobian f (B k ω) (S k ω)) J :=
  probabilityLimit_of_dist_zero μ _ _ J
    (nativeAverageJacobian_covariance_probability_difference μ f hf B S K hS) hJ

theorem nativeAMPJacobian_randomCovariance_stateRow_limit
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k n, Fintype (I k n)]
    [∀ k n, Nonempty (I k n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z : (k : ℕ) → Sample k → NativeAMPState (I k) P)
    (n : S) (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : PseudoLipschitzTwoRowLimit μ (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) ρ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (t : ℕ)
    (hf : t ≠ 0 → NativeRowMapRegular (f n (t-1)))
    (hK : ProbabilityLimit μ (fun k ω => ((z k ω).previousCovariance n).val)
      (nativeOracleSavedCovariance K t n).val) :
    ProbabilityLimit μ (fun k ω => nativeAMPJacobian f t (z k ω) n)
      (nativeStatePopulationJacobian f K t n ρ) := by
  by_cases ht : t = 0
  · subst t
    intro ε hε
    change Tendsto (fun k => (μ k).real {ω : Sample k | ε ≤ dist
      (0 : EuclideanSpace ℝ (P n × P n)) 0}) atTop (𝓝 0)
    have he (k : ℕ) : {ω : Sample k | ε ≤ dist (0 : EuclideanSpace ℝ (P n × P n)) 0} = ∅ := by
      simp [hε.not_le]
    simp only [he, measureReal_empty]
    exact tendsto_const_nhds
  · simp only [nativeAMPJacobian, nativeStatePopulationJacobian, if_neg ht]
    exact nativeAverageJacobian_randomCovariance_limit μ (f n (t-1)) (hf ht)
      (fun k ω => (z k ω).previousField n) (fun k ω => (z k ω).previousCovariance n)
      (nativeOracleSavedCovariance K t n) hK _
      (nativeAverageJacobian_stateRow_limit μ A z n ρ hrow (f n (t-1)) (hf ht) _)

end AmpLean
