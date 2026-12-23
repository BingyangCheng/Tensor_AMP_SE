import AmpLean.ProbabilityProducts

/-! A converging-approximations principle for scalar statistics on varying
probability spaces. The approximation parameter is fixed before the system
size tends to infinity. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem probabilityLimit_of_approximations {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ)
    (Y T : ℕ → (n : ℕ) → Ω n → ℝ) (y t : ℕ → ℝ) (x : ℝ)
    (hY : ∀ k, ProbabilityLimit μ (Y k) (y k))
    (hT : ∀ k, ProbabilityLimit μ (T k) (t k))
    (hy : Tendsto y atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 0))
    (hbound : ∀ k n ω, |X n ω - Y k n ω| ≤ T k n ω) :
    ProbabilityLimit μ X x := by
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  have hk := (ht.eventually (Metric.ball_mem_nhds 0 he)).and
    (hy.eventually (Metric.ball_mem_nhds x he))
  obtain ⟨k, htk, hyk⟩ := hk.exists
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at htk hyk
  apply squeeze_zero (fun n => measureReal_nonneg) _
    (show Tendsto (fun n => (μ n).real {ω | ε / 4 ≤ dist (Y k n ω) (y k)} +
      (μ n).real {ω | ε / 4 ≤ dist (T k n ω) (t k)}) atTop (𝓝 0) from by
        simpa using (hY k (ε / 4) he).add (hT k (ε / 4) he))
  intro n
  apply le_trans (measureReal_mono (μ := μ n) (show
    {ω | ε ≤ dist (X n ω) x} ⊆
      {ω | ε / 4 ≤ dist (Y k n ω) (y k)} ∪
      {ω | ε / 4 ≤ dist (T k n ω) (t k)} from by
        intro ω hω
        by_contra h
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, Real.dist_eq] at h
        have hx := abs_sub_le (X n ω) (Y k n ω) x
        have hyy := abs_sub_le (Y k n ω) (y k) x
        have htt := abs_add (T k n ω - t k) (t k)
        rw [sub_add_cancel] at htt
        have hb := hbound k n ω
        have htval := le_abs_self (T k n ω)
        simp only [Set.mem_setOf_eq, Real.dist_eq] at hω
        linarith)) (measureReal_union_le _ _)

end AmpLean
