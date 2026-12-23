import AmpLean.WassersteinTwoTests

/-! Deterministic PL(2) integral continuity under primal W2 convergence.
The estimate uses the fixed target second moment; it does not require a
separately postulated uniform moment bound or an optimal coupling. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem wassersteinTwo_tendsto_tests {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : ℕ → SecondMomentLaw E) (ν : SecondMomentLaw E)
    (hW : Tendsto (fun n => wassersteinTwo (μ n) ν) atTop (𝓝 0))
    (f : E → ℝ) (L : ℝ≥0) (hf : PseudoLipschitzTwoWith L f) :
    Tendsto (fun n => ∫ x, f x ∂(μ n).measure) atTop (𝓝 (∫ x, f x ∂ν.measure)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (half_pos hε)
    ((L : ℝ) * (1 + ∫ y, ‖y‖^2 ∂ν.measure))
  let B := (L : ℝ) * (1 + 2 / δ)
  have herr := (hW.pow 2).const_mul B
  have hz : B * (0 : ℝ)^2 = 0 := by ring
  rw [hz] at herr
  filter_upwards [herr.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq]
  have hb := pseudoLipschitzTwo_wassersteinTwo_bound (μ n) ν hf δ hδ
  change B * (wassersteinTwo (μ n) ν)^2 < ε / 2 at hn
  change |(∫ x, f x ∂(μ n).measure) - ∫ x, f x ∂ν.measure| ≤
    (L : ℝ) * δ * (1 + ∫ y, ‖y‖^2 ∂ν.measure) +
      B * (wassersteinTwo (μ n) ν)^2 at hb
  nlinarith

end AmpLean
