import AmpLean.GaussianRowAverage
import AmpLean.ProbabilityProducts

/-! Normalized squared coupling error controls Lipschitz row averages.
The row functions may depend on the history. No boundedness or independence
of the errors is needed for this comparison. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem finiteRowAverage_sq_le {D : Type*} [Fintype D] [Nonempty D] (x : D → ℝ) :
    (finiteRowAverage x)^2 ≤ finiteRowAverage (fun i => (x i)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  simp only [Finset.card_univ] at h
  unfold finiteRowAverage
  rw [mul_pow]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹ ^ 2 * ((Fintype.card D : ℝ) * ∑ i, (x i)^2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (Fintype.card D : ℝ)⁻¹ * ∑ i, (x i)^2 := by
      have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp <;> ring

theorem finiteRowAverage_lipschitz_sq {D : Type*} [Fintype D] [Nonempty D]
    (φ : D → ℝ → ℝ) (K : ℝ≥0) (hφ : ∀ i, LipschitzWith K (φ i))
    (x y : D → ℝ) :
    (finiteRowAverage (fun i => φ i (x i)) - finiteRowAverage (fun i => φ i (y i)))^2 ≤
      (K : ℝ)^2 * finiteRowAverage (fun i => (x i - y i)^2) := by
  have he : finiteRowAverage (fun i => φ i (x i)) - finiteRowAverage (fun i => φ i (y i)) =
      finiteRowAverage (fun i => φ i (x i) - φ i (y i)) := by
    simp only [finiteRowAverage, Finset.sum_sub_distrib, mul_sub]
  rw [he]
  apply (finiteRowAverage_sq_le _).trans
  have hb (i : D) : (φ i (x i) - φ i (y i))^2 ≤ (K : ℝ)^2 * (x i - y i)^2 := by
    have h := (hφ i).dist_le_mul (x i) (y i)
    simp only [Real.dist_eq] at h
    have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K.coe_nonneg (abs_nonneg _))).mpr h
    simpa only [mul_pow, sq_abs] using hs
  calc
    _ ≤ finiteRowAverage (fun i => (K : ℝ)^2 * (x i - y i)^2) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hb i)) (by positivity)
    _ = _ := by simp only [finiteRowAverage, ← Finset.mul_sum]; ring

theorem probabilityLimit_zero_of_square {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ)
    (hX : ProbabilityLimit μ (fun n ω => (X n ω)^2) 0) : ProbabilityLimit μ X 0 := by
  intro ε hε
  apply squeeze_zero (fun n => measureReal_nonneg) _ (hX (ε^2) (sq_pos_of_pos hε))
  intro n
  apply measureReal_mono
  · intro ω hω
    have hx : ε ≤ |X n ω| := by simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] using hω
    have hs := (sq_le_sq₀ hε.le (abs_nonneg (X n ω))).mpr hx
    simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (sq_nonneg (X n ω)), sq_abs] using hs
  · finiteness

theorem lipschitz_row_average_coupling_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (φ : (n : ℕ) → Ω n → D n → ℝ → ℝ) (K : ℝ≥0)
    (hφ : ∀ n ω i, LipschitzWith K (φ n ω i)) (X Y : (n : ℕ) → Ω n → D n → ℝ)
    (herr : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i - Y n ω i)^2)) 0) :
    ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => φ n ω i (X n ω i)) -
      finiteRowAverage (fun i => φ n ω i (Y n ω i))) 0 := by
  apply probabilityLimit_zero_of_square μ _
  apply probabilityLimit_zero_of_nonneg_le μ _
    (fun n ω => (K : ℝ)^2 * finiteRowAverage (fun i => (X n ω i - Y n ω i)^2))
    (fun _ _ => sq_nonneg _)
    (fun n ω => finiteRowAverage_lipschitz_sq (φ n ω) K (hφ n ω) (X n ω) (Y n ω))
  exact probabilityLimit_zero_const_mul μ _ herr ((K : ℝ)^2)

end AmpLean
