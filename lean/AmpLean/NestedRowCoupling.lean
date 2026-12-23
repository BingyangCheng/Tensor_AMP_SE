import AmpLean.NestedProbabilityApproximation
import AmpLean.PseudoLipschitzRowCoupling
import AmpLean.WassersteinTwoContinuity

/-! Nested same-row L2 comparison transfers complete PL(2) row laws.
Reference second moments come from the approximating row law itself; their
population limits need only be eventually bounded. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem pseudoLipschitzTwo_row_coupling_nested
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X : (n : ℕ) → Ω n → I n → E) (Y : ℕ → (n : ℕ) → Ω n → I n → E)
    (herr : NestedProbabilitySmall P
      (fun k n ω => finiteRowAverage (fun i => ‖X n ω i-Y k n ω i‖^2)))
    (m : ℕ → ℝ) (M : ℝ) (hmM : ∀ᶠ k in atTop, m k ≤ M)
    (hm : ∀ k, ProbabilityLimit P
      (fun n ω => finiteRowAverage (fun i => ‖Y k n ω i‖^2)) (m k))
    (f : E → ℝ) (L : ℝ≥0) (hf : PseudoLipschitzTwoWith L f) :
    NestedProbabilitySmall P (fun k n ω =>
      |finiteRowAverage (fun i => f (X n ω i)) -
        finiteRowAverage (fun i => f (Y k n ω i))|) := by
  intro q hq ζ hζ
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (half_pos hq) ((L : ℝ)*(2+M))
  let B := (L : ℝ)*(1+2/δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨τ,hτ,hsmall'⟩ := exists_pos_mul_lt (half_pos hq) B
  filter_upwards [herr τ hτ (ζ/2) (by positivity),hmM] with k hk hmk
  have hmoment := (hm k 1 zero_lt_one).eventually
    (gt_mem_nhds (show (0 : ℝ) < ζ/2 by positivity))
  filter_upwards [hk,hmoment] with n herror hmomentn
  have hsub : {ω | q < |finiteRowAverage (fun i => f (X n ω i)) -
        finiteRowAverage (fun i => f (Y k n ω i))|} ⊆
      {ω | τ < finiteRowAverage (fun i => ‖X n ω i-Y k n ω i‖^2)} ∪
      {ω | 1 ≤ dist (finiteRowAverage (fun i => ‖Y k n ω i‖^2)) (m k)} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_le, Real.dist_eq] at h
    have hY : finiteRowAverage (fun i => ‖Y k n ω i‖^2) ≤ M+1 := by
      have hu := (abs_lt.mp h.2).2
      linarith
    have hfirst := mul_le_mul_of_nonneg_left
      (show 1+finiteRowAverage (fun i => ‖Y k n ω i‖^2) ≤ 2+M by linarith)
      (show 0 ≤ (L : ℝ)*δ by positivity)
    have hsecond := mul_le_mul_of_nonneg_left h.1 hB
    have hb := pseudoLipschitzTwo_row_coupling_bound (X n ω) (Y k n ω) f L hf δ hδ
    change |finiteRowAverage (fun i => f (X n ω i)) -
      finiteRowAverage (fun i => f (Y k n ω i))| ≤
      (L : ℝ)*δ*(1+finiteRowAverage (fun i => ‖Y k n ω i‖^2)) +
      B*finiteRowAverage (fun i => ‖X n ω i-Y k n ω i‖^2) at hb
    change q < |finiteRowAverage (fun i => f (X n ω i)) -
      finiteRowAverage (fun i => f (Y k n ω i))| at hω
    nlinarith
  have hb := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
  linarith

theorem pseudoLipschitzTwoRowLimit_of_nested_l2
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X : (n : ℕ) → Ω n → I n → E) (Y : ℕ → (n : ℕ) → Ω n → I n → E)
    (ρ : ℕ → Measure E) (ν : Measure E)
    (herr : NestedProbabilitySmall P
      (fun k n ω => finiteRowAverage (fun i => ‖X n ω i-Y k n ω i‖^2)))
    (hY : ∀ k, PseudoLipschitzTwoRowLimit P (Y k) (ρ k))
    (hpop : ∀ (f : E → ℝ) (L : ℝ≥0), PseudoLipschitzTwoWith L f →
      Tendsto (fun k => ∫ x, f x ∂ρ k) atTop (𝓝 (∫ x, f x ∂ν))) :
    PseudoLipschitzTwoRowLimit P X ν := by
  have hm := hpop (fun x => ‖x‖^2) 1 pseudoLipschitzTwo_norm_sq
  have hmM : ∀ᶠ k in atTop, (∫ x, ‖x‖^2 ∂ρ k) ≤ (∫ x, ‖x‖^2 ∂ν)+1 := by
    filter_upwards [hm.eventually (gt_mem_nhds
      (show (∫ x, ‖x‖^2 ∂ν) < (∫ x, ‖x‖^2 ∂ν)+1 by linarith))] with k hk
    exact hk.le
  intro f L hf
  exact probabilityLimit_of_nested_approximations P _ _ _ _
    (fun k => hY k f L hf) (hpop f L hf)
    (pseudoLipschitzTwo_row_coupling_nested P X Y herr _ _ hmM
      (fun k => hY k (fun x => ‖x‖^2) 1 pseudoLipschitzTwo_norm_sq) f L hf)

theorem pseudoLipschitzTwoRowLimit_of_nested_wasserstein
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X : (n : ℕ) → Ω n → I n → E) (Y : ℕ → (n : ℕ) → Ω n → I n → E)
    (ρ : ℕ → SecondMomentLaw E) (ν : SecondMomentLaw E)
    (herr : NestedProbabilitySmall P
      (fun k n ω => finiteRowAverage (fun i => ‖X n ω i-Y k n ω i‖^2)))
    (hY : ∀ k, PseudoLipschitzTwoRowLimit P (Y k) (ρ k).measure)
    (hw : Tendsto (fun k => wassersteinTwo (ρ k) ν) atTop (𝓝 0)) :
    PseudoLipschitzTwoRowLimit P X ν.measure :=
  pseudoLipschitzTwoRowLimit_of_nested_l2 P X Y (fun k => (ρ k).measure) ν.measure herr hY
    (wassersteinTwo_tendsto_tests ρ ν hw)

end AmpLean
