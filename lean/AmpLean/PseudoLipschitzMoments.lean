import AmpLean.PseudoLipschitzRowLimit
import AmpLean.ProbabilityProducts

/-! The old PL(2) induction hypothesis supplies BL tests and joint coordinate
moments. Finite-family probability convergence does not require independence. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 800000

theorem probabilityLimit_pi {Ω : ℕ → Type*} {R : Type*} [Fintype R]
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → R → E) (x : R → E)
    (h : ∀ r, ProbabilityLimit μ (fun n ω => X n ω r) (x r)) :
    ProbabilityLimit μ X x := by
  intro ε hε
  have ht : Tendsto (fun n => ∑ r, (μ n).real {ω | ε ≤ dist (X n ω r) (x r)})
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun r _ => h r ε hε)
  apply squeeze_zero (fun _ => measureReal_nonneg) _ ht
  intro n
  apply le_trans (measureReal_mono (μ := μ n) (show
    {ω | ε ≤ dist (X n ω) x} ⊆ ⋃ r, {ω | ε ≤ dist (X n ω r) (x r)} from by
      intro ω hω
      by_contra hn
      have hc : ∀ r, dist (X n ω r) (x r) < ε := by
        simpa only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] using hn
      exact (not_lt.mpr hω) ((dist_pi_lt_iff hε).mpr hc)))
    (measureReal_iUnion_fintype_le _)

theorem lipschitz_pseudoLipschitzTwo {E : Type*} [SeminormedAddCommGroup E]
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) : PseudoLipschitzTwoWith L f := by
  intro x y
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at h
  apply h.trans
  have hn : 1 ≤ 1 + ‖x‖ + ‖y‖ := by linarith [norm_nonneg x, norm_nonneg y]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn L.coe_nonneg) (norm_nonneg (x-y))

theorem pseudoLipschitzTwo_norm_sq {E : Type*} [SeminormedAddCommGroup E] :
    PseudoLipschitzTwoWith 1 (fun x : E => ‖x‖^2) := by
  intro x y
  simp only [NNReal.coe_one, one_mul]
  rw [show ‖x‖^2 - ‖y‖^2 = (‖x‖-‖y‖)*(‖x‖+‖y‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  calc
    _ ≤ ‖x-y‖*(‖x‖+‖y‖) :=
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
        (add_nonneg (norm_nonneg x) (norm_nonneg y))
    _ ≤ _ := by nlinarith [norm_nonneg (x-y)]

theorem pseudoLipschitzTwo_coordinate_product {R : Type*} [Fintype R] (r t : R) :
    PseudoLipschitzTwoWith 1 (fun x : EuclideanSpace ℝ R => x r * x t) := by
  intro x y
  simp only [NNReal.coe_one, one_mul]
  have hr : |x r-y r| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) r
  have ht : |x t-y t| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) t
  have hx : |x r| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x r
  have hy : |y t| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y t
  rw [show x r*x t-y r*y t = x r*(x t-y t)+(x r-y r)*y t by ring]
  calc
    _ ≤ |x r| * |x t-y t| + |x r-y r| * |y t| := by
      simpa only [abs_mul] using abs_add (x r*(x t-y t)) ((x r-y r)*y t)
    _ ≤ ‖x‖*‖x-y‖+‖x-y‖*‖y‖ := add_le_add
      (mul_le_mul hx ht (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul hr hy (abs_nonneg _) (norm_nonneg _))
    _ ≤ _ := by nlinarith [norm_nonneg (x-y)]

theorem PseudoLipschitzTwoRowLimit.boundedLipschitz {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) (H : (n : ℕ) → Θ n → D n → E)
    (ρ : Measure E) (h : PseudoLipschitzTwoRowLimit ν H ρ) :
    BoundedLipschitzRowLimit ν H ρ := by
  intro f L hf _ _
  exact h f L (lipschitz_pseudoLipschitzTwo hf)

theorem PseudoLipschitzTwoRowLimit.coordinate_moments {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] {R : Type*} [Fintype R]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (H : (n : ℕ) → Θ n → D n → EuclideanSpace ℝ R)
    (ρ : Measure (EuclideanSpace ℝ R)) (h : PseudoLipschitzTwoRowLimit ν H ρ) :
    ProbabilityLimit ν (fun n θ r t => finiteRowAverage (fun i => H n θ i r * H n θ i t))
      (fun r t => ∫ x, x r*x t ∂ρ) := by
  apply probabilityLimit_pi (R := R) (E := R → ℝ)
  intro r
  apply probabilityLimit_pi (R := R) (E := ℝ)
  intro t
  exact h (fun x : EuclideanSpace ℝ R => x r * x t) 1
    (pseudoLipschitzTwo_coordinate_product r t)

end AmpLean
