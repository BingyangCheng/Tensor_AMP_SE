import AmpLean.NativeTrajectoryRows
import AmpLean.WassersteinTwoTransfer

/-! Transfer of the complete native trajectory law through the actual
normalized state discrepancy. The two paths may depend on the same tensor. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 2400000

theorem nativeTrajectory_difference_probability_limit
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k n, Fintype (I k n)]
    [∀ n, Fintype (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z w : (k : ℕ) → Sample k → ℕ → NativeAMPState (I k) P) (T : ℕ)
    (herr : ∀ δ > 0, Tendsto (fun k => (μ k).real {ω | ∃ t ≤ T,
      ¬ NativeAMPStateError (z k ω t) (w k ω t) δ}) atTop (𝓝 0)) (n : S) :
    ProbabilityLimit μ (fun k ω => finiteRowAverage (fun i =>
      ‖nativeTrajectoryRow (A k ω) (z k ω) n T i-
        nativeTrajectoryRow (A k ω) (w k ω) n T i‖^2)) 0 := by
  intro ε hε
  let c : ℝ := 2*(T : ℝ)+1
  have hc : 0 < c := by dsimp [c]; positivity
  let δ : ℝ := Real.sqrt (ε/(2*c))
  have hd : 0 < ε/(2*c) := div_pos hε (by positivity)
  have hδ : 0 < δ := Real.sqrt_pos.mpr hd
  have hsmall : c*δ^2 = ε/2 := by
    dsimp only [δ]
    rw [Real.sq_sqrt hd.le]
    field_simp
    ring
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (herr δ hδ)
  intro k
  apply measureReal_mono
  · intro ω hω
    by_cases he : ∀ t ≤ T, NativeAMPStateError (z k ω t) (w k ω t) δ
    swap
    · push_neg at he
      exact he
    exfalso
    have hb := nativeTrajectory_average_difference_bound (A k ω) (z k ω) (w k ω)
      n T hδ.le he
    have hn : 0 ≤ finiteRowAverage (fun i =>
        ‖nativeTrajectoryRow (A k ω) (z k ω) n T i-
          nativeTrajectoryRow (A k ω) (w k ω) n T i‖^2) := by
      unfold finiteRowAverage
      positivity
    have hlarge : ε ≤ finiteRowAverage (fun i =>
        ‖nativeTrajectoryRow (A k ω) (z k ω) n T i-
          nativeTrajectoryRow (A k ω) (w k ω) n T i‖^2) := by
      simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_of_nonneg hn] using hω
    change _ ≤ c*δ^2 at hb
    rw [hsmall] at hb
    exact (not_lt.mpr hlarge) (hb.trans_lt (by linarith))
  · finiteness

theorem nativeTrajectory_wasserstein_transfer
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k n, Fintype (I k n)]
    [∀ k n, Nonempty (I k n)] [∀ n, Fintype (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z w : (k : ℕ) → Sample k → ℕ → NativeAMPState (I k) P) (T : ℕ)
    (herr : ∀ δ > 0, Tendsto (fun k => (μ k).real {ω | ∃ t ≤ T,
      ¬ NativeAMPStateError (z k ω t) (w k ω t) δ}) atTop (𝓝 0))
    (ρ : (n : S) → SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)))
    (hrow : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω) (w k ω) n T)) (ρ n)) 0) :
    ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (A k ω) (z k ω) n T)) (ρ n)) 0 := by
  intro n
  exact empirical_wassersteinTwo_limit_of_l2 μ _ _ (ρ n)
    (nativeTrajectory_difference_probability_limit μ A z w T herr n) (hrow n)

end AmpLean
