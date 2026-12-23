import AmpLean.RowLawTransport
import AmpLean.NestedProbabilityApproximation

/-! Complete row laws under bounded linear projections and removal of an
independent sample-space extension. The projection may have a nontrivial
kernel; an isometry hypothesis would exclude forgetting dither coordinates. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem PseudoLipschitzTwoWith.comp_continuousLinearMap
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : F → ℝ} {L : ℝ≥0} (hf : PseudoLipschitzTwoWith L f) (A : E →L[ℝ] F) :
    PseudoLipschitzTwoWith (L*max 1 ‖A‖₊*‖A‖₊) (fun x => f (A x)) := by
  intro x y
  have hM1 : (1 : ℝ) ≤ max 1 ‖A‖ := le_max_left _ _
  have hMA : ‖A‖ ≤ max 1 ‖A‖ := le_max_right _ _
  have hbase : 1+‖A x‖+‖A y‖ ≤ max 1 ‖A‖*(1+‖x‖+‖y‖) := by
    have hx := (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hMA (norm_nonneg x))
    have hy := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right hMA (norm_nonneg y))
    nlinarith
  have hdiff : ‖A x-A y‖ ≤ ‖A‖*‖x-y‖ := by rw [← A.map_sub]; exact A.le_opNorm _
  calc
    _ ≤ (L : ℝ)*(1+‖A x‖+‖A y‖)*‖A x-A y‖ := hf (A x) (A y)
    _ ≤ (L : ℝ)*(max 1 ‖A‖*(1+‖x‖+‖y‖))*(‖A‖*‖x-y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbase L.coe_nonneg) hdiff
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one,
        coe_nnnorm]; ring

theorem pseudoLipschitzTwoRowLimit_continuousLinearMap
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (μ : (n : ℕ) → Measure (Ω n)) (H : (n : ℕ) → Ω n → D n → E)
    (ρ : Measure E) (hrow : PseudoLipschitzTwoRowLimit μ H ρ) (A : E →L[ℝ] F) :
    PseudoLipschitzTwoRowLimit μ (fun n ω i => A (H n ω i)) (ρ.map A) := by
  intro f L hf
  have hi : (∫ x, f x ∂ρ.map A) = ∫ x, f (A x) ∂ρ :=
    integral_map A.continuous.measurable.aemeasurable hf.continuous.measurable.aestronglyMeasurable
  exact (congrArg (fun z : ℝ => ProbabilityLimit μ
    (fun n ω => finiteRowAverage (fun i => f (A (H n ω i)))) z) hi).mpr
      (hrow (fun x => f (A x)) (L*max 1 ‖A‖₊*‖A‖₊) (hf.comp_continuousLinearMap A))

theorem pseudoLipschitzTwoRowLimit_product_fst_iff {Ω G D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (G n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : (n : ℕ) → Measure (G n)) [∀ n, IsProbabilityMeasure (ν n)]
    (H : (n : ℕ) → Ω n → D n → E) (ρ : Measure E) :
    PseudoLipschitzTwoRowLimit (fun n => (μ n).prod (ν n)) (fun n z i => H n z.1 i) ρ ↔
      PseudoLipschitzTwoRowLimit μ H ρ := by
  constructor
  · intro h f L hf
    exact (probabilityLimit_product_fst_iff μ ν
      (fun n ω => finiteRowAverage (fun i => f (H n ω i)))) _ |>.mp (h f L hf)
  · intro h f L hf
    exact (probabilityLimit_product_fst_iff μ ν
      (fun n ω => finiteRowAverage (fun i => f (H n ω i)))) _ |>.mpr (h f L hf)

end AmpLean
