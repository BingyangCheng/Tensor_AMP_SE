import AmpLean.EmpiricalTransportCoupling
import AmpLean.PseudoLipschitzMoments

/-! Full-vector PL(2) row laws are stable under vanishing same-index L2 path
error. The reference row law supplies its own second-moment probability limit;
no separately assumed uniform empirical moment bound or row independence is
needed. This is the analytic transfer used after a path comparison is proved. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1500000

theorem pseudoLipschitzTwo_row_coupling_bound
    {I E : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (X Y : I → E) (f : E → ℝ) (L : ℝ≥0) (hf : PseudoLipschitzTwoWith L f)
    (δ : ℝ) (hδ : 0 < δ) :
    |finiteRowAverage (fun i => f (X i)) - finiteRowAverage (fun i => f (Y i))| ≤
      (L : ℝ) * δ * (1 + finiteRowAverage (fun i => ‖Y i‖^2)) +
        (L : ℝ) * (1 + 2 / δ) * finiteRowAverage (fun i => ‖X i-Y i‖^2) := by
  have h := pseudoLipschitzTwo_coupling_bound
    (empiricalSecondMomentLaw X) (empiricalSecondMomentLaw Y) hf
    (empiricalRowCoupling X Y) δ hδ
  rw [empiricalRowCoupling_cost] at h
  simpa only [empiricalSecondMomentLaw, empiricalRowMeasure_integral] using h

theorem pseudoLipschitzTwo_row_coupling_probabilityLimit
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X Y : (n : ℕ) → Ω n → I n → E)
    (herr : ProbabilityLimit P
      (fun n ω => finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2)) 0)
    (m : ℝ) (hm : ProbabilityLimit P
      (fun n ω => finiteRowAverage (fun i => ‖Y n ω i‖^2)) m)
    (f : E → ℝ) (L : ℝ≥0) (hf : PseudoLipschitzTwoWith L f) :
    ProbabilityLimit P (fun n ω => finiteRowAverage (fun i => f (X n ω i)) -
      finiteRowAverage (fun i => f (Y n ω i))) 0 := by
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (half_pos hε) ((L : ℝ) * (2 + |m|))
  let B := (L : ℝ) * (1 + 2 / δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨τ,hτ,hsmall'⟩ := exists_pos_mul_lt (half_pos hε) B
  apply squeeze_zero (fun n => measureReal_nonneg) _
    (show Tendsto (fun n =>
      (P n).real {ω | 1 ≤ dist (finiteRowAverage (fun i => ‖Y n ω i‖^2)) m} +
      (P n).real {ω | τ ≤ dist (finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2)) 0})
      atTop (𝓝 0) from by simpa only [add_zero] using (hm 1 zero_lt_one).add (herr τ hτ))
  intro n
  apply le_trans (measureReal_mono (μ := P n) (show
    {ω | ε ≤ dist (finiteRowAverage (fun i => f (X n ω i)) -
      finiteRowAverage (fun i => f (Y n ω i))) 0} ⊆
    {ω | 1 ≤ dist (finiteRowAverage (fun i => ‖Y n ω i‖^2)) m} ∪
    {ω | τ ≤ dist (finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2)) 0} from by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, Real.dist_eq, sub_zero] at h
    have hmoment : finiteRowAverage (fun i => ‖Y n ω i‖^2) ≤ |m| + 1 := by
      have ht := (abs_lt.mp h.1).2
      linarith [le_abs_self m]
    have hcost : finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2) ≤ τ :=
      (le_abs_self _).trans h.2.le
    have hfirst := mul_le_mul_of_nonneg_left
      (show 1 + finiteRowAverage (fun i => ‖Y n ω i‖^2) ≤ 2 + |m| by linarith)
      (show 0 ≤ (L : ℝ) * δ by positivity)
    have hsecond := mul_le_mul_of_nonneg_left hcost hB
    have hb := pseudoLipschitzTwo_row_coupling_bound (X n ω) (Y n ω) f L hf δ hδ
    change |finiteRowAverage (fun i => f (X n ω i)) - finiteRowAverage (fun i => f (Y n ω i))| ≤
      (L : ℝ) * δ * (1 + finiteRowAverage (fun i => ‖Y n ω i‖^2)) +
        B * finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2) at hb
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hω
    nlinarith)) (measureReal_union_le _ _)

theorem pseudoLipschitzTwoRowLimit_of_l2
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X Y : (n : ℕ) → Ω n → I n → E) (ρ : Measure E)
    (herr : ProbabilityLimit P
      (fun n ω => finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2)) 0)
    (hY : PseudoLipschitzTwoRowLimit P Y ρ) : PseudoLipschitzTwoRowLimit P X ρ := by
  intro f L hf
  have hm := hY (fun y => ‖y‖^2) 1 pseudoLipschitzTwo_norm_sq
  have he := pseudoLipschitzTwo_row_coupling_probabilityLimit P X Y herr _ hm f L hf
  have h := probabilityLimit_continuousAt P _ (0,∫ x, f x ∂ρ)
    (probabilityLimit_prod P _ _ _ _ he (hY f L hf))
    (fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  simpa only [sub_add_cancel, zero_add] using h

end AmpLean
