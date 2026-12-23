import AmpLean.QuadraticCouplings

/-! PL(2) test estimates from the primal quadratic transport distance.
The estimate uses only the target second moment. Taking the infimum does not
require an optimal coupling, including for random empirical source laws. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1400000

theorem PseudoLipschitzTwoWith.transport_pointwise
    {E : Type*} [NormedAddCommGroup E] {L : ℝ≥0} {f : E → ℝ}
    (hf : PseudoLipschitzTwoWith L f) (δ : ℝ) (hδ : 0 < δ) (x y : E) :
    |f x - f y| ≤ (L : ℝ) *
      (δ * (1 + ‖y‖^2) + (1 + 2 / δ) * ‖x-y‖^2) := by
  have hx : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  have hs : (1 + ‖x-y‖ + 2 * ‖y‖) * ‖x-y‖ ≤
      δ * (1 + ‖y‖^2) + (1 + 2 / δ) * ‖x-y‖^2 := by
    apply (mul_le_mul_left hδ).mp
    have he : δ * (δ * (1 + ‖y‖^2) + (1 + 2 / δ) * ‖x-y‖^2) =
        δ^2 * (1 + ‖y‖^2) + (δ + 2) * ‖x-y‖^2 := by
      field_simp
      ring
    rw [he]
    nlinarith [sq_nonneg (‖x-y‖ - δ), sq_nonneg (δ * ‖y‖ - ‖x-y‖),
      mul_nonneg hδ.le (norm_nonneg (x-y))]
  calc
    _ ≤ (L : ℝ) * (1 + ‖x‖ + ‖y‖) * ‖x-y‖ := hf x y
    _ ≤ (L : ℝ) * ((1 + ‖x-y‖ + 2 * ‖y‖) * ‖x-y‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs L.coe_nonneg

section Laws
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ ν : SecondMomentLaw E) {L : ℝ≥0} {f : E → ℝ}

theorem pseudoLipschitzTwo_coupling_bound (hf : PseudoLipschitzTwoWith L f)
    (coupling : LawCoupling μ ν) (δ : ℝ) (hδ : 0 < δ) :
    |(∫ x, f x ∂μ.measure) - ∫ x, f x ∂ν.measure| ≤
      (L : ℝ) * δ * (1 + ∫ y, ‖y‖^2 ∂ν.measure) +
        (L : ℝ) * (1 + 2 / δ) * quadraticCouplingCost μ ν coupling := by
  have hfm := hf.continuous.measurable
  have hfx := hf.integrable μ.measure μ.secondMoment
  have hfy := hf.integrable ν.measure ν.secondMoment
  have hx : Integrable (fun z : E × E => f z.1) coupling.measure :=
    ((coupling.fst_preserving μ ν).integrable_comp hfx.aestronglyMeasurable).mpr hfx
  have hy : Integrable (fun z : E × E => f z.2) coupling.measure :=
    ((coupling.snd_preserving μ ν).integrable_comp hfy.aestronglyMeasurable).mpr hfy
  have hy2 : Integrable (fun z : E × E => ‖z.2‖^2) coupling.measure :=
    ((coupling.snd_preserving μ ν).integrable_comp
      ν.secondMoment.aestronglyMeasurable).mpr ν.secondMoment
  have hc := coupling.quadratic_cost_integrable μ ν
  have ha : Integrable (fun z : E × E => (L : ℝ) * δ * (1 + ‖z.2‖^2)) coupling.measure :=
    ((integrable_const (1 : ℝ)).add hy2).const_mul ((L : ℝ) * δ)
  have hb : Integrable (fun z : E × E =>
      (L : ℝ) * (1 + 2 / δ) * ‖z.1-z.2‖^2) coupling.measure :=
    hc.const_mul ((L : ℝ) * (1 + 2 / δ))
  calc
    _ = |∫ z, (f z.1 - f z.2) ∂coupling.measure| := by
      rw [integral_sub hx hy, coupling.integral_fst μ ν f hfm, coupling.integral_snd μ ν f hfm]
    _ ≤ ∫ z, |f z.1 - f z.2| ∂coupling.measure := abs_integral_le_integral_abs
    _ ≤ ∫ z : E × E, (L : ℝ) * δ * (1 + ‖z.2‖^2) +
        (L : ℝ) * (1 + 2 / δ) * ‖z.1-z.2‖^2 ∂coupling.measure := by
      apply integral_mono (hx.sub hy).abs (ha.add hb)
      intro z
      change |f z.1 - f z.2| ≤ (L : ℝ) * δ * (1 + ‖z.2‖^2) +
        (L : ℝ) * (1 + 2 / δ) * ‖z.1-z.2‖^2
      convert hf.transport_pointwise δ hδ z.1 z.2 using 1
      ring
    _ = _ := by
      rw [integral_add ha hb, integral_const_mul, integral_const_mul,
        integral_add (integrable_const (1 : ℝ)) hy2]
      rw [coupling.integral_snd μ ν (fun y => ‖y‖^2) (by fun_prop)]
      simp [quadraticCouplingCost]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem quadraticCouplingCost_affine_inf (X A B : ℝ) (hB : 0 ≤ B)
    (h : ∀ coupling : LawCoupling μ ν, X ≤ A + B * quadraticCouplingCost μ ν coupling) :
    X ≤ A + B * wassersteinTwoSq μ ν := by
  rcases eq_or_lt_of_le hB with hzero | hpos
  · simpa only [← hzero, zero_mul, add_zero] using h (independentLawCoupling μ ν)
  · have hlo : (X-A) / B ≤ wassersteinTwoSq μ ν := by
      apply le_csInf (s := Set.range (quadraticCouplingCost μ ν))
        ⟨quadraticCouplingCost μ ν (independentLawCoupling μ ν),
          ⟨independentLawCoupling μ ν, rfl⟩⟩
      rintro _ ⟨coupling,rfl⟩
      apply (div_le_iff₀ hpos).mpr
      nlinarith [h coupling]
    have hh := (div_le_iff₀ hpos).mp hlo
    nlinarith

theorem pseudoLipschitzTwo_wassersteinTwo_bound (hf : PseudoLipschitzTwoWith L f)
    (δ : ℝ) (hδ : 0 < δ) :
    |(∫ x, f x ∂μ.measure) - ∫ x, f x ∂ν.measure| ≤
      (L : ℝ) * δ * (1 + ∫ y, ‖y‖^2 ∂ν.measure) +
        (L : ℝ) * (1 + 2 / δ) * (wassersteinTwo μ ν)^2 := by
  rw [wassersteinTwo_sq]
  exact quadraticCouplingCost_affine_inf μ ν _ _ _ (by positivity)
    (fun coupling => pseudoLipschitzTwo_coupling_bound μ ν hf coupling δ hδ)

end Laws

theorem wassersteinTwo_probabilityLimit_tests
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (μ : (n : ℕ) → Ω n → SecondMomentLaw E) (ν : SecondMomentLaw E)
    (hw : ProbabilityLimit P (fun n ω => wassersteinTwo (μ n ω) ν) 0)
    (f : E → ℝ) (L : ℝ≥0) (hf : PseudoLipschitzTwoWith L f) :
    ProbabilityLimit P (fun n ω => ∫ x, f x ∂(μ n ω).measure)
      (∫ x, f x ∂ν.measure) := by
  have hsquare := probabilityLimit_continuousAt P _ 0 hw
    (fun r : ℝ => r^2) (by fun_prop)
  simp only [zero_pow (by decide : 2 ≠ 0)] at hsquare
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (half_pos hε)
    ((L : ℝ) * (1 + ∫ y, ‖y‖^2 ∂ν.measure))
  let B := (L : ℝ) * (1 + 2 / δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨τ,hτ,hsmall'⟩ := exists_pos_mul_lt (half_pos hε) B
  apply squeeze_zero (fun n => measureReal_nonneg)
    (fun n => measureReal_mono (μ := P n) (show
      {ω | ε ≤ dist (∫ x, f x ∂(μ n ω).measure) (∫ x, f x ∂ν.measure)} ⊆
        {ω | τ ≤ dist ((wassersteinTwo (μ n ω) ν)^2) 0} from by
      intro ω hω
      by_contra h
      have hc : (wassersteinTwo (μ n ω) ν)^2 < τ := by
        simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg (sq_nonneg (wassersteinTwo (μ n ω) ν))] at h
        exact lt_of_not_ge h
      have hb := pseudoLipschitzTwo_wassersteinTwo_bound (μ n ω) ν hf δ hδ
      have hmul := mul_le_mul_of_nonneg_left hc.le hB
      change B * (wassersteinTwo (μ n ω) ν)^2 ≤ B * τ at hmul
      change |(∫ x, f x ∂(μ n ω).measure) - ∫ x, f x ∂ν.measure| ≤
        (L : ℝ) * δ * (1 + ∫ y, ‖y‖^2 ∂ν.measure) +
          B * (wassersteinTwo (μ n ω) ν)^2 at hb
      simp only [Set.mem_setOf_eq, Real.dist_eq] at hω
      nlinarith)) (hsquare τ hτ)

end AmpLean
