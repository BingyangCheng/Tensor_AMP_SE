import AmpLean.ProbabilityProducts

/-! A discrepancy vanishing in probability transfers a deterministic
metric-space limit. No independence or measurability of the discrepancy
is needed for the outer-measure event bound. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean

theorem probabilityLimit_of_dist_zero
    {Sample : ℕ → Type*} [∀ k, MeasurableSpace (Sample k)]
    {E : Type*} [PseudoMetricSpace E]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (X Y : (k : ℕ) → Sample k → E) (y : E)
    (herr : ProbabilityLimit μ (fun k ω => dist (X k ω) (Y k ω)) 0)
    (hY : ProbabilityLimit μ Y y) : ProbabilityLimit μ X y := by
  intro ε hε
  have he : 0 < ε/2 := by positivity
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (show Tendsto (fun k =>
      (μ k).real {ω | ε/2 ≤ dist (dist (X k ω) (Y k ω)) 0} +
      (μ k).real {ω | ε/2 ≤ dist (Y k ω) y}) atTop (𝓝 0) from by
        simpa using (herr (ε/2) he).add (hY (ε/2) he))
  intro k
  apply le_trans (measureReal_mono (μ := μ k) (show
    {ω | ε ≤ dist (X k ω) y} ⊆
      {ω | ε/2 ≤ dist (dist (X k ω) (Y k ω)) 0} ∪
      {ω | ε/2 ≤ dist (Y k ω) y} from ?_)) (measureReal_union_le _ _)
  intro ω hω
  by_cases hd : ε/2 ≤ dist (dist (X k ω) (Y k ω)) 0
  · exact Or.inl hd
  · right
    have hs : dist (X k ω) (Y k ω) < ε/2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using lt_of_not_ge hd
    change ε/2 ≤ dist (Y k ω) y
    have ht := dist_triangle (X k ω) (Y k ω) y
    change ε ≤ dist (X k ω) y at hω
    linarith

end AmpLean
