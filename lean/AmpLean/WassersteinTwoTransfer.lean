import AmpLean.QuadraticCouplingGluing
import AmpLean.EmpiricalTransportCoupling

/-! Probability transfer through a vanishing W2 discrepancy, using actual
coupling gluing. In the empirical case the discrepancy is supplied by the
same-index normalized L2 path error. No independence is imposed on the paths. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 1000000

theorem wassersteinTwo_probabilityLimit_trans
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X Y Z : (n : ℕ) → Ω n → SecondMomentLaw E)
    (hXY : ProbabilityLimit P (fun n ω => wassersteinTwo (X n ω) (Y n ω)) 0)
    (hYZ : ProbabilityLimit P (fun n ω => wassersteinTwo (Y n ω) (Z n ω)) 0) :
    ProbabilityLimit P (fun n ω => wassersteinTwo (X n ω) (Z n ω)) 0 := by
  have hp : ProbabilityLimit P
      (fun n ω => (wassersteinTwo (X n ω) (Y n ω), wassersteinTwo (Y n ω) (Z n ω)))
      ((0 : ℝ), (0 : ℝ)) :=
    probabilityLimit_prod P
      (fun n ω => wassersteinTwo (X n ω) (Y n ω))
      (fun n ω => wassersteinTwo (Y n ω) (Z n ω)) (0 : ℝ) (0 : ℝ) hXY hYZ
  have hb : ProbabilityLimit P (fun n ω =>
      2 * (wassersteinTwo (X n ω) (Y n ω))^2 +
        2 * (wassersteinTwo (Y n ω) (Z n ω))^2) 0 := by
    have h :=
      probabilityLimit_continuousAt P
        (fun n ω => (wassersteinTwo (X n ω) (Y n ω), wassersteinTwo (Y n ω) (Z n ω)))
        ((0 : ℝ), (0 : ℝ)) hp
        (fun z : ℝ × ℝ => 2 * z.1^2 + 2 * z.2^2) (by fun_prop)
    have hz : 2 * (0 : ℝ)^2 + 2 * (0 : ℝ)^2 = 0 := by norm_num
    exact (congrArg (fun c : ℝ => ProbabilityLimit P (fun n ω =>
      2 * (wassersteinTwo (X n ω) (Y n ω))^2 +
        2 * (wassersteinTwo (Y n ω) (Z n ω))^2) c) hz).mp h
  have hsq := probabilityLimit_zero_of_nonneg_le P
    (fun n ω => wassersteinTwoSq (X n ω) (Z n ω)) _
    (fun n ω => wassersteinTwoSq_nonneg _ _)
    (fun n ω => by simpa only [wassersteinTwo_sq] using
      wassersteinTwoSq_triangle_bound (X n ω) (Y n ω) (Z n ω)) hb
  simpa only [Real.sqrt_zero, wassersteinTwo] using
    probabilityLimit_continuousAt P _ 0 hsq Real.sqrt Real.continuous_sqrt.continuousAt

theorem empirical_wassersteinTwo_limit_of_l2
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X Y : (n : ℕ) → Ω n → I n → E) (ρ : SecondMomentLaw E)
    (herr : ProbabilityLimit P
      (fun n ω => finiteRowAverage (fun i => ‖X n ω i-Y n ω i‖^2)) 0)
    (hY : ProbabilityLimit P
      (fun n ω => wassersteinTwo (empiricalSecondMomentLaw (Y n ω)) ρ) 0) :
    ProbabilityLimit P
      (fun n ω => wassersteinTwo (empiricalSecondMomentLaw (X n ω)) ρ) 0 := by
  exact wassersteinTwo_probabilityLimit_trans P _ _ (fun _ _ => ρ)
    (empirical_wassersteinTwo_probabilityLimit_of_l2 P X Y herr) hY

end AmpLean
