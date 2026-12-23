import AmpLean.ProbabilityDomination

/-! Joint probability limits and sums without independence assumptions. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem probabilityLimit_prod {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (Y : (n : ℕ) → Ω n → F)
    (x : E) (y : F) (hX : ProbabilityLimit μ X x) (hY : ProbabilityLimit μ Y y) :
    ProbabilityLimit μ (fun n ω => (X n ω,Y n ω)) (x,y) := by
  intro ε hε
  apply squeeze_zero (fun n => measureReal_nonneg) _
    (show Tendsto (fun n => (μ n).real {ω | ε ≤ dist (X n ω) x} +
      (μ n).real {ω | ε ≤ dist (Y n ω) y}) atTop (𝓝 0) from by
        simpa using (hX ε hε).add (hY ε hε))
  intro n
  apply le_trans (measureReal_mono (μ := μ n) (show
    {ω | ε ≤ dist (X n ω,Y n ω) (x,y)} ⊆
      {ω | ε ≤ dist (X n ω) x} ∪ {ω | ε ≤ dist (Y n ω) y} from by
        intro ω hω
        simpa only [Set.mem_setOf_eq, Prod.dist_eq, le_max_iff] using hω))
    (measureReal_union_le _ _)

theorem probabilityLimit_zero_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → ℝ)
    (hX : ProbabilityLimit μ X 0) (hY : ProbabilityLimit μ Y 0) :
    ProbabilityLimit μ (fun n ω => X n ω + Y n ω) 0 := by
  simpa using probabilityLimit_continuousAt μ _ (0,0)
    (probabilityLimit_prod μ X Y 0 0 hX hY)
    (fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)

end AmpLean
