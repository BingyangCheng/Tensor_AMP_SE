import AmpLean.RowLipschitzCoupling

/-! Transfer of row second moments and history cross moments through an L2
coupling. No independence or pointwise bound on the coupling error is needed. -/

open MeasureTheory

namespace AmpLean

theorem finiteRowAverage_cross_sq_le {D : Type*} [Fintype D] (x y : D → ℝ) :
    (finiteRowAverage (fun i => x i*y i))^2 ≤
      finiteRowAverage (fun i => (x i)^2) * finiteRowAverage (fun i => (y i)^2) := by
  have h := mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y) (sq_nonneg (Fintype.card D : ℝ)⁻¹)
  unfold finiteRowAverage
  nlinarith only [h]

theorem finiteRowAverage_square_difference_bound {D : Type*} [Fintype D]
    (x y : D → ℝ) :
    (finiteRowAverage (fun i => (x i)^2) - finiteRowAverage (fun i => (y i)^2))^2 ≤
      finiteRowAverage (fun i => (x i-y i)^2) *
        (2*finiteRowAverage (fun i => (x i-y i)^2) + 8*finiteRowAverage (fun i => (y i)^2)) := by
  have he : finiteRowAverage (fun i => (x i)^2) - finiteRowAverage (fun i => (y i)^2) =
      finiteRowAverage (fun i => (x i-y i)*(x i+y i)) := by
    simp only [finiteRowAverage, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  apply (finiteRowAverage_cross_sq_le _ _).trans
  have hb : finiteRowAverage (fun i => (x i+y i)^2) ≤
      2*finiteRowAverage (fun i => (x i-y i)^2) + 8*finiteRowAverage (fun i => (y i)^2) := by
    calc
      _ ≤ finiteRowAverage (fun i => 2*(x i-y i)^2 + 8*(y i)^2) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum _) (by positivity)
        intro i hi
        nlinarith only [sq_nonneg (x i-3*y i)]
      _ = _ := by simp only [finiteRowAverage, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  exact mul_le_mul_of_nonneg_left hb (by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem row_square_difference_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → D n → ℝ) (L : ℝ)
    (herr : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i-Y n ω i)^2)) 0)
    (hY : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (Y n ω i)^2)) L) :
    ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i)^2) -
      finiteRowAverage (fun i => (Y n ω i)^2)) 0 := by
  have hj := probabilityLimit_prod μ _ _ 0 L herr hY
  have hb := probabilityLimit_continuousAt μ _ (0,L) hj
    (fun z : ℝ×ℝ => z.1*(2*z.1+8*z.2)) (by fun_prop)
  simp only [zero_mul] at hb
  apply probabilityLimit_zero_of_square μ _
  exact probabilityLimit_zero_of_nonneg_le μ _ _ (fun _ _ => sq_nonneg _)
    (fun n ω => finiteRowAverage_square_difference_bound (X n ω) (Y n ω)) hb

theorem row_second_moment_coupling_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → D n → ℝ) (L : ℝ)
    (herr : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i-Y n ω i)^2)) 0)
    (hY : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (Y n ω i)^2)) L) :
    ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i)^2)) L := by
  have hd := row_square_difference_probability_limit μ X Y L herr hY
  have h := probabilityLimit_continuousAt μ _ (0,L)
    (probabilityLimit_prod μ _ _ 0 L hd hY) (fun z : ℝ×ℝ => z.1+z.2) (by fun_prop)
  simpa only [sub_add_cancel, zero_add] using h

theorem row_cross_difference_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (U X Y : (n : ℕ) → Ω n → D n → ℝ) (L : ℝ)
    (herr : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i-Y n ω i)^2)) 0)
    (hU : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (U n ω i)^2)) L) :
    ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => U n ω i*X n ω i) -
      finiteRowAverage (fun i => U n ω i*Y n ω i)) 0 := by
  have hj := probabilityLimit_prod μ _ _ L 0 hU herr
  have hb := probabilityLimit_continuousAt μ _ (L,0) hj
    (fun z : ℝ×ℝ => z.1*z.2) (by fun_prop)
  simp only [mul_zero] at hb
  have he (n : ℕ) (ω : Ω n) :
      finiteRowAverage (fun i => U n ω i*X n ω i) -
        finiteRowAverage (fun i => U n ω i*Y n ω i) =
          finiteRowAverage (fun i => U n ω i*(X n ω i-Y n ω i)) := by
    simp only [finiteRowAverage, mul_sub, Finset.sum_sub_distrib]
  simp only [he]
  apply probabilityLimit_zero_of_square μ _
  exact probabilityLimit_zero_of_nonneg_le μ _ _ (fun _ _ => sq_nonneg _)
    (fun n ω => finiteRowAverage_cross_sq_le (U n ω) (fun i => X n ω i-Y n ω i)) hb

theorem row_cross_moment_coupling_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (U X Y : (n : ℕ) → Ω n → D n → ℝ) (L R : ℝ)
    (herr : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (X n ω i-Y n ω i)^2)) 0)
    (hU : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => (U n ω i)^2)) L)
    (hUY : ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => U n ω i*Y n ω i)) R) :
    ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i => U n ω i*X n ω i)) R := by
  have hd := row_cross_difference_probability_limit μ U X Y L herr hU
  have h := probabilityLimit_continuousAt μ _ (0,R)
    (probabilityLimit_prod μ _ _ 0 R hd hUY) (fun z : ℝ×ℝ => z.1+z.2) (by fun_prop)
  simpa only [sub_add_cancel, zero_add] using h

end AmpLean
