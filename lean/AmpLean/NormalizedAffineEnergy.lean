import AmpLean.SourceMeanProbability

/-! Combining a normalized conditional mean with an unnormalized innovation.
The sqrt(d) factor is kept explicit to match the finite source coordinates. -/

open MeasureTheory

namespace AmpLean

noncomputable def normalizedAffineSample {D : Type*} [Fintype D]
    (m u : D → ℝ) : D → ℝ :=
  fun i => m i + (Real.sqrt (Fintype.card D))⁻¹ * u i

theorem normalized_vector_energy {D : Type*} [Fintype D] (u : D → ℝ) :
    (∑ i, ((Real.sqrt (Fintype.card D))⁻¹ * u i)^2) =
      (∑ i, (u i)^2) / (Fintype.card D : ℝ) := by
  simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum,
    div_eq_mul_inv, mul_comm]

theorem normalizedAffineSample_energy_bound {D : Type*} [Fintype D]
    (m b u v : D → ℝ) :
    ∑ i, (normalizedAffineSample m u i - normalizedAffineSample b v i)^2 ≤
      2 * ((∑ i, (m i - b i)^2) + (∑ i, (u i - v i)^2) / (Fintype.card D : ℝ)) := by
  have h := vector_sq_error_triangle (normalizedAffineSample m u)
    (normalizedAffineSample b u) (normalizedAffineSample b v)
  have he : (fun i => normalizedAffineSample m u i - normalizedAffineSample b u i) =
      fun i => m i - b i := by funext i; unfold normalizedAffineSample; ring
  have hn : (fun i => normalizedAffineSample b u i - normalizedAffineSample b v i) =
      fun i => (Real.sqrt (Fintype.card D))⁻¹ * (u i - v i) := by
    funext i; unfold normalizedAffineSample; ring
  change (∑ i, (normalizedAffineSample m u i - normalizedAffineSample b v i)^2) ≤
    2 * ((∑ i, ((fun j => normalizedAffineSample m u j - normalizedAffineSample b u j) i)^2) +
      ∑ i, ((fun j => normalizedAffineSample b u j - normalizedAffineSample b v j) i)^2) at h
  rw [he, hn, normalized_vector_energy] at h
  exact h

theorem normalizedAffineSample_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (m b u v : (n : ℕ) → Ω n → D n → ℝ)
    (hmean : ProbabilityLimit μ (fun n ω => ∑ i, (m n ω i - b n ω i)^2) 0)
    (hnoise : ProbabilityLimit μ (fun n ω =>
      (∑ i, (u n ω i - v n ω i)^2) / (Fintype.card (D n) : ℝ)) 0) :
    ProbabilityLimit μ (fun n ω => ∑ i,
      (normalizedAffineSample (m n ω) (u n ω) i -
        normalizedAffineSample (b n ω) (v n ω) i)^2) 0 := by
  apply probabilityLimit_zero_of_nonneg_le μ _
    (fun n ω => 2 * ((∑ i, (m n ω i - b n ω i)^2) +
      (∑ i, (u n ω i - v n ω i)^2) / (Fintype.card (D n) : ℝ)))
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω
    exact normalizedAffineSample_energy_bound _ _ _ _
  · exact probabilityLimit_zero_const_mul μ _ (probabilityLimit_zero_add μ _ _ hmean hnoise) 2

end AmpLean
