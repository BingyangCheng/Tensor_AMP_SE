import AmpLean.GaussianAffineMoments

/-! Moments of a fixed linear regression of old field rows. The input matrix
contains field-history moments, not query overlaps. -/

open MeasureTheory

namespace AmpLean

theorem finiteRowAverage_linear_square {D R : Type*} [Fintype D] [Fintype R]
    (W : D → R → ℝ) (β : R → ℝ) :
    finiteRowAverage (fun i => (∑ r, β r * W i r)^2) =
      ∑ r, ∑ q, (β r * β q) * finiteRowAverage (fun i => W i r * W i q) := by
  have he (i : D) : (∑ r, β r * W i r)^2 =
      ∑ r, ∑ q, (β r * β q) * (W i r * W i q) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro q hq
    ring
  simp only [finiteRowAverage, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem finiteRowAverage_linear_cross {D R : Type*} [Fintype D] [Fintype R]
    (u : D → ℝ) (W : D → R → ℝ) (β : R → ℝ) :
    finiteRowAverage (fun i => u i * ∑ r, β r * W i r) =
      ∑ r, β r * finiteRowAverage (fun i => u i * W i r) := by
  simp only [finiteRowAverage, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem linear_row_second_moment_probability_limit {Θ D : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [Fintype R]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (W : (n : ℕ) → Θ n → D n → R → ℝ) (β : R → ℝ) (C : R → R → ℝ)
    (hC : ProbabilityLimit ν
      (fun n θ r q => finiteRowAverage (fun i => W n θ i r * W n θ i q)) C) :
    ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (∑ r, β r * W n θ i r)^2))
      (∑ r, ∑ q, (β r * β q) * C r q) := by
  have h := probabilityLimit_continuousAt ν _ C hC
    (fun Z : R → R → ℝ => ∑ r, ∑ q, (β r * β q) * Z r q)
    (show ContinuousAt (fun Z : R → R → ℝ => ∑ r, ∑ q, (β r * β q) * Z r q) C from
      (show Continuous (fun Z : R → R → ℝ => ∑ r, ∑ q, (β r * β q) * Z r q) by
        fun_prop).continuousAt)
  simpa only [finiteRowAverage_linear_square] using h

theorem linear_row_cross_moment_probability_limit {Θ D : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [Fintype R]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (u : (n : ℕ) → Θ n → D n → ℝ) (W : (n : ℕ) → Θ n → D n → R → ℝ)
    (β c : R → ℝ)
    (hc : ProbabilityLimit ν
      (fun n θ r => finiteRowAverage (fun i => u n θ i * W n θ i r)) c) :
    ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => u n θ i * ∑ r, β r * W n θ i r))
      (∑ r, β r * c r) := by
  have h := probabilityLimit_continuousAt ν _ c hc
    (fun z : R → ℝ => ∑ r, β r * z r)
    (show ContinuousAt (fun z : R → ℝ => ∑ r, β r * z r) c from
      (show Continuous (fun z : R → ℝ => ∑ r, β r * z r) by fun_prop).continuousAt)
  simpa only [finiteRowAverage_linear_cross] using h

end AmpLean
