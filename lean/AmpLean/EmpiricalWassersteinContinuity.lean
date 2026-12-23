import AmpLean.WeightedTransportTriangle
import AmpLean.EmpiricalTransportCoupling

/-! The primal W2 distance of a finite empirical row array to a fixed
second-moment law is a Lipschitz, hence measurable, function of that array.
Repeated rows are allowed. No topology on the full space of random laws is
needed for this concrete empirical statistic. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

section Rows
variable {I E : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (X Y : I → E)

theorem empirical_wassersteinTwo_le_pi_norm :
    wassersteinTwo (empiricalSecondMomentLaw X) (empiricalSecondMomentLaw Y) ≤ ‖X-Y‖ := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmean : finiteRowAverage (fun i => ‖X i-Y i‖^2) ≤ ‖X-Y‖^2 := by
    calc
      _ ≤ (Fintype.card I : ℝ)⁻¹*∑ _ : I, ‖X-Y‖^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i hi
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm (X-Y) i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have h := (empirical_wassersteinTwo_sq_le X Y).trans hmean
  exact (sq_le_sq₀ (show 0 ≤ wassersteinTwo (empiricalSecondMomentLaw X)
    (empiricalSecondMomentLaw Y) from Real.sqrt_nonneg _) (norm_nonneg _)).mp h

variable [SecondCountableTopology E] [StandardBorelSpace E] (ν : SecondMomentLaw E)

theorem empirical_wassersteinTwo_fixed_difference :
    |wassersteinTwo (empiricalSecondMomentLaw X) ν-
      wassersteinTwo (empiricalSecondMomentLaw Y) ν| ≤ ‖X-Y‖ := by
  have hxy := (wassersteinTwo_triangle (empiricalSecondMomentLaw X)
    (empiricalSecondMomentLaw Y) ν).trans
      (add_le_add_right (empirical_wassersteinTwo_le_pi_norm X Y) _)
  have hyx := (wassersteinTwo_triangle (empiricalSecondMomentLaw Y)
    (empiricalSecondMomentLaw X) ν).trans
      (add_le_add_right (empirical_wassersteinTwo_le_pi_norm Y X) _)
  rw [norm_sub_rev Y X] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lipschitz_empirical_wassersteinTwo :
    LipschitzWith 1 (fun X : I → E => wassersteinTwo (empiricalSecondMomentLaw X) ν) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] using
    empirical_wassersteinTwo_fixed_difference X Y ν

theorem continuous_empirical_wassersteinTwo :
    Continuous (fun X : I → E => wassersteinTwo (empiricalSecondMomentLaw X) ν) :=
  (lipschitz_empirical_wassersteinTwo ν).continuous

theorem measurable_empirical_wassersteinTwo :
    Measurable (fun X : I → E => wassersteinTwo (empiricalSecondMomentLaw X) ν) :=
  (continuous_empirical_wassersteinTwo ν).measurable

end Rows

theorem measurable_empirical_wassersteinTwo_rows
    {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (H : Ω → I → E) (hH : ∀ i, Measurable (fun ω => H ω i)) (ν : SecondMomentLaw E) :
    Measurable (fun ω => wassersteinTwo (empiricalSecondMomentLaw (H ω)) ν) :=
  (measurable_empirical_wassersteinTwo ν).comp (measurable_pi_lambda _ hH)

theorem measurableSet_empirical_wassersteinTwo_tail
    {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (H : Ω → I → E) (hH : ∀ i, Measurable (fun ω => H ω i)) (ν : SecondMomentLaw E) (ε : ℝ) :
    MeasurableSet {ω | ε ≤ wassersteinTwo (empiricalSecondMomentLaw (H ω)) ν} :=
  measurableSet_le measurable_const (measurable_empirical_wassersteinTwo_rows H hH ν)

end AmpLean
