import AmpLean.EmpiricalWassersteinRows
import AmpLean.ProbabilityDomination

/-! The actual same-index coupling of two empirical row arrays. Its quadratic
cost is exactly the normalized squared row error, so an L2 path comparison
implies convergence of their empirical W2 discrepancy. Rows need not be
independent, and no optimal transport plan is selected. -/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace AmpLean
set_option maxHeartbeats 1200000

theorem empiricalRowMeasure_map {I E F : Type*} [Fintype I]
    [MeasurableSpace E] [MeasurableSpace F]
    (H : I → E) (f : E → F) (hf : Measurable f) :
    (empiricalRowMeasure H).map f = empiricalRowMeasure (fun i => f (H i)) := by
  calc
    _ = Measure.mapₗ f ((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (H i)) :=
      (Measure.mapₗ_apply_of_measurable hf _).symm
    _ = (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, (Measure.dirac (H i)).map f := by
      rw [map_smul, map_sum]
      simp only [Measure.mapₗ_apply_of_measurable hf]
    _ = _ := by simp only [Measure.map_dirac hf]; rfl

section Rows
variable {I E : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (X Y : I → E)

noncomputable def empiricalRowCoupling :
    LawCoupling (empiricalSecondMomentLaw X) (empiricalSecondMomentLaw Y) where
  measure := empiricalRowMeasure (fun i => (X i, Y i))
  probability := inferInstance
  fst_map := empiricalRowMeasure_map _ Prod.fst measurable_fst
  snd_map := empiricalRowMeasure_map _ Prod.snd measurable_snd

theorem empiricalRowCoupling_cost :
    quadraticCouplingCost (empiricalSecondMomentLaw X) (empiricalSecondMomentLaw Y)
      (empiricalRowCoupling X Y) = finiteRowAverage (fun i => ‖X i - Y i‖^2) := by
  exact empiricalRowMeasure_integral _ _

theorem empirical_wassersteinTwo_sq_le :
    (wassersteinTwo (empiricalSecondMomentLaw X) (empiricalSecondMomentLaw Y))^2 ≤
      finiteRowAverage (fun i => ‖X i-Y i‖^2) := by
  rw [wassersteinTwo_sq, ← empiricalRowCoupling_cost X Y]
  exact wassersteinTwoSq_le_cost _ _ (empiricalRowCoupling X Y)

theorem empirical_wassersteinTwo_le :
    wassersteinTwo (empiricalSecondMomentLaw X) (empiricalSecondMomentLaw Y) ≤
      Real.sqrt (finiteRowAverage (fun i => ‖X i-Y i‖^2)) := by
  apply Real.sqrt_le_sqrt
  simpa only [wassersteinTwo_sq] using empirical_wassersteinTwo_sq_le X Y

end Rows

theorem empirical_wassersteinTwo_probabilityLimit_of_l2
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X Y : (n : ℕ) → Ω n → I n → E)
    (herr : ProbabilityLimit P
      (fun n ω => finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2)) 0) :
    ProbabilityLimit P (fun n ω => wassersteinTwo
      (empiricalSecondMomentLaw (X n ω)) (empiricalSecondMomentLaw (Y n ω))) 0 := by
  have hsq := probabilityLimit_zero_of_nonneg_le P
    (fun n ω => wassersteinTwoSq
      (empiricalSecondMomentLaw (X n ω)) (empiricalSecondMomentLaw (Y n ω))) _
    (fun n ω => wassersteinTwoSq_nonneg _ _)
    (fun n ω => by simpa only [wassersteinTwo_sq] using
      empirical_wassersteinTwo_sq_le (X n ω) (Y n ω)) herr
  simpa only [Real.sqrt_zero, wassersteinTwo] using
    probabilityLimit_continuousAt P _ 0 hsq Real.sqrt Real.continuous_sqrt.continuousAt

end AmpLean
