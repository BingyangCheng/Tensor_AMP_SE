import AmpLean.ProbabilityApproximation
import AmpLean.ProbabilityHistoryLift

/-! Converging approximations with nested probability tails. The ambient
index tends to infinity for each fixed approximation index. No fixed-index
vanishing of the comparison error or diagonal parameter choice is assumed. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

def NestedProbabilitySmall {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (E : ℕ → (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ q > 0, ∀ ζ > 0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
    (μ n).real {ω | q < E k n ω} ≤ ζ

theorem probabilityLimit_of_nested_approximations {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ) (Y : ℕ → (n : ℕ) → Ω n → ℝ)
    (y : ℕ → ℝ) (x : ℝ)
    (hY : ∀ k, ProbabilityLimit μ (Y k) (y k))
    (hy : Tendsto y atTop (𝓝 x))
    (herr : NestedProbabilitySmall μ (fun k n ω => |X n ω-Y k n ω|)) :
    ProbabilityLimit μ X x := by
  intro ε hε
  have he : 0 < ε/4 := by positivity
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le measureReal_nonneg)
  · intro ζ hζ
    have hk := (herr (ε/4) he (ζ/2) (by positivity)).and
      (hy.eventually (Metric.ball_mem_nhds x he))
    obtain ⟨k,hkn,hyk⟩ := hk.exists
    have hn := (hY k (ε/4) he).eventually
      (gt_mem_nhds (show (0 : ℝ) < ζ/2 by positivity))
    filter_upwards [hkn,hn] with n herror hlimit
    have hsub : {ω | ε ≤ dist (X n ω) x} ⊆
        {ω | ε/4 < |X n ω-Y k n ω|} ∪
          {ω | ε/4 ≤ dist (Y k n ω) (y k)} := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_le] at h
      have htri := abs_sub_le (X n ω) (Y k n ω) x
      have htri' := abs_sub_le (Y k n ω) (y k) x
      simp only [Metric.mem_ball, Real.dist_eq] at hyk
      simp only [Set.mem_setOf_eq, Real.dist_eq] at h hω
      linarith
    have hb := (measureReal_mono (μ := μ n) hsub).trans (measureReal_union_le _ _)
    linarith

theorem NestedProbabilitySmall.of_eventual_square_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (E U : ℕ → (n : ℕ) → Ω n → ℝ)
    (hE : NestedProbabilitySmall μ E) (hE0 : ∀ k n ω, 0 ≤ E k n ω)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ᶠ n in atTop, ∀ k ω, U k n ω ≤ C*(E k n ω)^2) :
    NestedProbabilitySmall μ U := by
  intro q hq ζ hζ
  have hr : 0 < Real.sqrt (q/C) := Real.sqrt_pos.mpr (div_pos hq hC)
  filter_upwards [hE (Real.sqrt (q/C)) hr ζ hζ] with k hk
  filter_upwards [hk,hbound] with n hn hbn
  apply le_trans (measureReal_mono (μ := μ n) (show
    {ω | q < U k n ω} ⊆ {ω | Real.sqrt (q/C) < E k n ω} from by
      intro ω hω
      by_contra h
      have hx : E k n ω ≤ Real.sqrt (q/C) := le_of_not_gt h
      have hs := mul_self_le_mul_self (hE0 k n ω) hx
      have hsqrt := Real.sq_sqrt (le_of_lt (div_pos hq hC))
      have hc := mul_le_mul_of_nonneg_left hs hC.le
      have hcancel : C*(q/C) = q := mul_div_cancel₀ q (ne_of_gt hC)
      change q < U k n ω at hω
      nlinarith [hbn k ω])) hn

theorem probabilityLimit_product_fst_iff {Θ G : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (G n)]
    {E : Type*} [PseudoMetricSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (μ : (n : ℕ) → Measure (G n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Θ n → E) (x : E) :
    ProbabilityLimit (fun n => (ν n).prod (μ n)) (fun n z => X n z.1) x ↔
      ProbabilityLimit ν X x := by
  constructor
  · intro h ε hε
    have he (n : ℕ) : {z : Θ n × G n | ε ≤ dist (X n z.1) x} =
        {θ | ε ≤ dist (X n θ) x} ×ˢ Set.univ := by ext z; simp
    simpa only [he, measureReal_prod_prod, measureReal_univ_eq_one, mul_one] using h ε hε
  · exact probabilityLimit_product_fst ν μ X x

end AmpLean
