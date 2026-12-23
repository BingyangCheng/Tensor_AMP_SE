import AmpLean.RowLawTransfer
import AmpLean.NormalizedAffineEnergy

/-! Connecting the normalized fields in the source coupling to unscaled row
tests. The factor d in the row energy cancels exactly. -/

open MeasureTheory

namespace AmpLean

theorem finiteRowAverage_unscale_error {D : Type*} [Fintype D] [Nonempty D]
    (x y : D → ℝ) :
    finiteRowAverage (fun i => (Real.sqrt (Fintype.card D) * x i -
      Real.sqrt (Fintype.card D) * y i)^2) = ∑ i, (x i - y i)^2 := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [finiteRowAverage, ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

theorem boundedLipschitzRowLimit_normalized_scalar_coupling {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → E) (X Y : (n : ℕ) → Θ n → D n → ℝ)
    (ρ : Measure (E × ℝ))
    (hY : BoundedLipschitzRowLimit ν
      (fun n θ i => (H n θ i,Real.sqrt (Fintype.card (D n)) * Y n θ i)) ρ)
    (herr : ProbabilityLimit ν (fun n θ => ∑ i, (X n θ i - Y n θ i)^2) 0) :
    BoundedLipschitzRowLimit ν
      (fun n θ i => (H n θ i,Real.sqrt (Fintype.card (D n)) * X n θ i)) ρ := by
  apply boundedLipschitzRowLimit_scalar_coupling ν H _ _ ρ hY
  simpa only [finiteRowAverage_unscale_error] using herr

end AmpLean
