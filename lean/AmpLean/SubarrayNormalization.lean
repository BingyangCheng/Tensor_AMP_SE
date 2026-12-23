import AmpLean.ProbabilityPullback
import AmpLean.RowMomentCoupling

/-! A positive limiting row proportion preserves vanishing normalized L2
errors under coordinate restriction. The total/group dimension ratio is kept
explicit rather than absorbed into an unspecified constant. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem subarray_square_sum_le {D U : Type*} [Fintype D] [Fintype U]
    (e : U → D) (he : Function.Injective e) (x : D → ℝ) :
    (∑ i : U, (x (e i))^2) ≤ ∑ i : D, (x i)^2 := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.image e, (x j)^2 :=
      (Finset.sum_image (fun i _ j _ hij => he hij)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

theorem subarray_unscale_error {D U : Type*} [Fintype D] [Fintype U]
    (e : U → D) (x y : D → ℝ) :
    finiteRowAverage (fun i : U => (Real.sqrt (Fintype.card D)*x (e i) -
      Real.sqrt (Fintype.card D)*y (e i))^2) =
      ((Fintype.card D : ℝ) / Fintype.card U) * ∑ i : U, (x (e i)-y (e i))^2 := by
  simp only [finiteRowAverage, ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.mul_sum]
  ring

theorem subarray_unscale_error_bound {D U : Type*} [Fintype D] [Fintype U]
    (e : U → D) (he : Function.Injective e) (x y : D → ℝ) :
    finiteRowAverage (fun i : U => (Real.sqrt (Fintype.card D)*x (e i) -
      Real.sqrt (Fintype.card D)*y (e i))^2) ≤
      ((Fintype.card D : ℝ) / Fintype.card U) * ∑ i : D, (x i-y i)^2 := by
  rw [subarray_unscale_error]
  exact mul_le_mul_of_nonneg_left (subarray_square_sum_le e he (fun i => x i-y i)) (by positivity)

theorem subarray_card_tendsto_atTop {D U : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] [∀ n, Fintype (U n)]
    (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => (Fintype.card (U n) : ℝ) / Fintype.card (D n)) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    Tendsto (fun n => (Fintype.card (U n) : ℝ)) atTop atTop := by
  have h := hprop.pos_mul_atTop hlam hdim
  have he (n : ℕ) : ((Fintype.card (U n) : ℝ) / Fintype.card (D n)) * Fintype.card (D n) =
      Fintype.card (U n) := div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)
  simpa only [he] using h

theorem subarray_inverse_proportion_limit {D U : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, Fintype (U n)] (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => (Fintype.card (U n) : ℝ) / Fintype.card (D n)) atTop (𝓝 lam)) :
    Tendsto (fun n => (Fintype.card (D n) : ℝ) / Fintype.card (U n)) atTop (𝓝 lam⁻¹) := by
  simpa only [inv_div] using hprop.inv₀ hlam.ne'

theorem subarray_error_probability_limit {Ω D U : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, Fintype (U n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (e : (n : ℕ) → U n → D n) (he : ∀ n, Function.Injective (e n))
    (X Y : (n : ℕ) → Ω n → D n → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => (Fintype.card (U n) : ℝ) / Fintype.card (D n)) atTop (𝓝 lam))
    (herr : ProbabilityLimit μ (fun n ω => ∑ i, (X n ω i-Y n ω i)^2) 0) :
    ProbabilityLimit μ (fun n ω => finiteRowAverage (fun i : U n =>
      (Real.sqrt (Fintype.card (D n))*X n ω (e n i) -
       Real.sqrt (Fintype.card (D n))*Y n ω (e n i))^2)) 0 := by
  have hr := probabilityLimit_deterministic μ _ lam⁻¹ (subarray_inverse_proportion_limit lam hlam hprop)
  have hj := probabilityLimit_prod μ _ _ lam⁻¹ 0 hr herr
  have hb := probabilityLimit_continuousAt μ _ (lam⁻¹,0) hj
    (fun z : ℝ×ℝ => z.1*z.2) (by fun_prop)
  simp only [mul_zero] at hb
  exact probabilityLimit_zero_of_nonneg_le μ _ _
    (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (fun n ω => subarray_unscale_error_bound (e n) (he n) (X n ω) (Y n ω)) hb

end AmpLean
