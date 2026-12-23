import AmpLean.HistorySamplerRowTransfer
import AmpLean.FiniteSourceStepKernel

/-! A PL(2) transfer for the normalized source-field kernel. The Gaussian
sampler's good-event joint law follows from the original query-Gram bounds.
Its row limit and the target path's conditional-law invariant remain explicit
inputs; this lemma does not supply the chronological source induction. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 800000

/-- Transfer a full-row limit from the normalized source sampler to a target
path with the same history marginal and the same good-event conditional
kernel. The row map may restore the original field scale and retain static
covariates and the complete past. No target bound is imposed on bad events. -/
theorem finite_source_pseudoLipschitzTwoRowLimit_of_local_kernel
    {Ω Θ D I : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (I n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {p : ℕ} (hp : 3 ≤ p)
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (history : (n : ℕ) → Ω n → Θ n)
    (field : (n : ℕ) → Ω n → D n → ℝ)
    (hh : ∀ n, Measurable (history n)) (hf : ∀ n, Measurable (field n))
    (hhist : ∀ n, (μ n).map (history n) = ν n)
    (σ : (n : ℕ) → D n → S)
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ) (hF : ∀ n, Measurable (F n))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ) (hW : ∀ n, Measurable (W n))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (b : Option R → R → S → ℝ) (a c : ℝ) (ha : 0 < a) (hac : a ≤ c)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a c)ᶜ)
      atTop (𝓝 0))
    (rows : (n : ℕ) → Θ n × (D n → ℝ) → I n → E)
    (hr : ∀ n i, Measurable (fun z => rows n z i)) (ρ : Measure E) :
    let q := fun n θ r i => normalizedQueryMatrix (F n θ) i r
    let w := fun n θ (ri : R × D n) => normalizedQueryMatrix (W n θ) ri.2 ri.1
    let m := fun n θ => sourceCorrectedMean (σ n) (q n θ) γ (w n θ) b
    let sample := fun n (z : Θ n × (D n → ℝ)) =>
      sourceNormalizedFieldSample (σ n) (q n z.1) γ (m n z.1) z.2
    (∀ n, ∃ hq : Measurable (q n), ∃ hm : Measurable (m n),
      ((μ n).restrict (history n ⁻¹' sourceQueryGramEvent (F n) a c)).map
        (fun ω => (history n ω, field n ω)) =
      ((ν n).restrict (sourceQueryGramEvent (F n) a c)) ⊗ₘ
        sourceNormalizedFieldKernel (σ n) (q n) hq γ (m n) hm) →
    PseudoLipschitzTwoRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => rows n (z.1, sample n z)) ρ →
    PseudoLipschitzTwoRowLimit μ (fun n ω => rows n (history n ω, field n ω)) ρ := by
  dsimp only
  intro hlocal hrow
  choose hq hm hactual using hlocal
  apply history_sampler_pseudoLipschitzTwoRowLimit μ ν
    (fun n => standardGaussianVector (D n)) history field hh hf hhist
    (fun n z => sourceNormalizedFieldSample (σ n)
      (fun r i => normalizedQueryMatrix (F n z.1) i r) γ
      (sourceCorrectedMean (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ
        (fun ri => normalizedQueryMatrix (W n z.1) ri.2 ri.1) b) z.2)
    (fun n => measurable_sourceNormalizedFieldSample (σ n) _ (hq n) γ _ (hm n))
    (fun n => sourceNormalizedFieldKernel (σ n) _ (hq n) γ _ (hm n))
    (fun n => sourceQueryGramEvent (F n) a c)
    (fun n => measurableSet_sourceQueryGramEvent (F n) (hF n) a c)
    hbad hactual _ rows hr ρ hrow
  intro n
  obtain ⟨hq', hm', hlaw⟩ := finite_source_normalized_field_joint_law hp
    (ν n) (σ n) (F n) (hF n) (W n) (hW n) γ γmin γmax hmin hγ b a c ha hac
  exact hlaw

end AmpLean
