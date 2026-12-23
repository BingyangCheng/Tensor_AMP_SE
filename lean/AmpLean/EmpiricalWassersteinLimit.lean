import AmpLean.SoftQuantizationApproximation
import AmpLean.QuantizedTransportBound
import AmpLean.ProbabilityFinitePrefix

/-! The converse PL(2)-to-W2 implication for empirical row laws, proved
using finite soft quantization and finite-family probability convergence.
No independence, uniform test-class limit, or optimal-plan selector is used. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2600000

theorem probabilityLimit_zero_of_arbitrarily_small_upper_limits
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (X : (n : ℕ) → Ω n → ℝ) (hX : ∀ n ω, 0 ≤ X n ω)
    (hupper : ∀ ε > 0, ∃ (Y : (n : ℕ) → Ω n → ℝ) (y : ℝ),
      y < ε ∧ ProbabilityLimit P Y y ∧ ∀ n ω, X n ω ≤ Y n ω) :
    ProbabilityLimit P X 0 := by
  intro ε hε
  obtain ⟨Y,y,hy,hY,hbound⟩ := hupper ε hε
  have hp := probabilityLimit_bad_neighborhood P Y y hY (Set.Iio ε) (gt_mem_nhds hy)
  apply squeeze_zero (fun n => measureReal_nonneg) _ hp
  intro n
  apply measureReal_mono
  · intro ω hω
    have hx : ε ≤ X n ω := by
      simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hX n ω)] using hω
    exact not_lt.mpr (hx.trans (hbound n ω))
  · finiteness

theorem pseudoLipschitzTwoRowLimit_empirical_wassersteinTwo
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    [∀ n, Nonempty (D n)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (H : (n : ℕ) → Ω n → D n → E) (ν : SecondMomentLaw E)
    (hrow : PseudoLipschitzTwoRowLimit P H ν.measure) :
    ProbabilityLimit P (fun n ω => wassersteinTwo (empiricalSecondMomentLaw (H n ω)) ν) 0 := by
  have hsq : ProbabilityLimit P
      (fun n ω => wassersteinTwoSq (empiricalSecondMomentLaw (H n ω)) ν) 0 := by
    apply probabilityLimit_zero_of_arbitrarily_small_upper_limits P _
      (fun n ω => wassersteinTwoSq_nonneg _ _)
    intro ε hε
    obtain ⟨I,inst,q,K,hK,hsmall⟩ := finiteSoftQuantizer_small_cost ν (ε/16) (by positivity)
    letI := inst
    let c := ∫ x, q.cost x ∂ν.measure
    let cH := fun n ω => finiteRowAverage (fun i => q.cost (H n ω i))
    let mH := fun n ω j => finiteRowAverage (fun i => q.weight j (H n ω i))
    obtain ⟨L,hL⟩ := q.cost_pseudoLipschitzTwo K hK
    have hc : ProbabilityLimit P cH c := hrow q.cost L hL
    have hm : ProbabilityLimit P mH (q.mass ν) := probabilityLimit_pi P mH _
      (fun j => hrow (q.weight j) (K j) (lipschitz_pseudoLipschitzTwo (hK j)))
    obtain ⟨B,hB,hdiam⟩ := finite_center_squared_diameter_bound q.center
    let Y := fun n ω => 4*(cH n ω+c+B*∑ j, |mH n ω j-q.mass ν j|)
    have hy : ProbabilityLimit P Y (8*c) := by
      have h := probabilityLimit_continuousAt P _ _
        (probabilityLimit_prod P cH mH c (q.mass ν) hc hm)
        (fun z : ℝ × (I → ℝ) => 4*(z.1+c+B*∑ j, |z.2 j-q.mass ν j|)) (by fun_prop)
      simpa only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero,
        show 4*(c+c)=8*c by ring] using h
    refine ⟨Y,8*c,by dsimp [c]; linarith,hy,?_⟩
    intro n ω
    have h := q.wassersteinTwoSq_bound (empiricalSecondMomentLaw (H n ω)) ν B hB hdiam
    simpa only [FiniteSoftQuantizer.mass, empiricalSecondMomentLaw,
      empiricalRowMeasure_integral] using h
  simpa only [wassersteinTwo, Real.sqrt_zero] using
    probabilityLimit_continuousAt P _ 0 hsq Real.sqrt Real.continuous_sqrt.continuousAt

theorem pseudoLipschitzTwoRowLimit_eventual_empiricalWassersteinTwo
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (H : (n : ℕ) → Ω n → D n → E) (ν : SecondMomentLaw E)
    (hne : ∀ᶠ n in atTop, Nonempty (D n))
    (hrow : PseudoLipschitzTwoRowLimit P H ν.measure) :
    ProbabilityLimit P (fun n ω => empiricalWassersteinTwo (H n ω) ν) 0 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hne
  letI : ∀ n, Nonempty (D (n+N)) := fun n => hN (n+N) (by omega)
  have hr := (pseudoLipschitzTwoRowLimit_shift_iff P H ν.measure N).mpr hrow
  have hw := pseudoLipschitzTwoRowLimit_empirical_wassersteinTwo
    (fun n => P (n+N)) (fun n => H (n+N)) ν hr
  apply (probabilityLimit_shift_iff P (fun n ω => empiricalWassersteinTwo (H n ω) ν) 0 N).mp
  simpa only [empiricalWassersteinTwo_nonempty] using hw

end AmpLean
