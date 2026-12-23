import Mathlib

/-! Convergence in probability to a deterministic limit, allowing the sample
space and probability measure to change with the ambient dimension. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

def ProbabilityLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (x : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ε ≤ dist (X n ω) x}) atTop (𝓝 0)

/-- Continuous mapping at the deterministic limit. Continuity away from that
limit is not required, which permits inverse matrices with singular inputs. -/
theorem probabilityLimit_continuousAt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (x : E) (hX : ProbabilityLimit μ X x)
    (f : E → F) (hf : ContinuousAt f x) :
    ProbabilityLimit μ (fun n ω => f (X n ω)) (f x) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  apply squeeze_zero (fun n => measureReal_nonneg)
    (fun n => measureReal_mono (μ := μ n) (show
      {ω | ε ≤ dist (f (X n ω)) (f x)} ⊆ {ω | δ ≤ dist (X n ω) x} from by
        intro ω hω
        by_contra h
        exact (not_lt_of_ge hω) (hd (lt_of_not_ge h))))
    (hX δ hδ)

/-- A neighborhood of the deterministic limit has asymptotically full mass.
This is a consequence of the probability limit, not an extra good-event premise. -/
theorem probabilityLimit_bad_neighborhood {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (x : E) (hX : ProbabilityLimit μ X x)
    (U : Set E) (hU : U ∈ 𝓝 x) :
    Tendsto (fun n => (μ n).real {ω | X n ω ∉ U}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  apply squeeze_zero (fun n => measureReal_nonneg)
    (fun n => measureReal_mono (μ := μ n) (show
      {ω | X n ω ∉ U} ⊆ {ω | δ ≤ dist (X n ω) x} from by
        intro ω hω
        by_contra h
        exact hω (hball (Metric.mem_ball.mpr (lt_of_not_ge h)))))
    (hX δ hδ)

end AmpLean
