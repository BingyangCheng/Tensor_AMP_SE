import AmpLean.LocalizedLawTransfer

/-! Transfer a sampler's full-row limit through a conditional-law invariant
on a good history event. The history and the new field are kept jointly, so
row reconstruction can retain all static covariates and past coordinates. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace AmpLean

/-- A target history/field pair and a product-space sampler with the same
restricted conditional kernel have the same PL(2) row limit when the omitted
history probability vanishes. The target kernel identity is an input. -/
theorem history_sampler_pseudoLipschitzTwoRowLimit
    {Ω Θ Ξ Z D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, MeasurableSpace (Ξ n)] [∀ n, MeasurableSpace (Z n)]
    [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (χ : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (χ n)]
    (history : (n : ℕ) → Ω n → Θ n) (field : (n : ℕ) → Ω n → Z n)
    (hh : ∀ n, Measurable (history n)) (hf : ∀ n, Measurable (field n))
    (hhist : ∀ n, (μ n).map (history n) = ν n)
    (sample : (n : ℕ) → Θ n × Ξ n → Z n) (hs : ∀ n, Measurable (sample n))
    (κ : (n : ℕ) → Kernel (Θ n) (Z n)) [∀ n, IsMarkovKernel (κ n)]
    (G : (n : ℕ) → Set (Θ n)) (hG : ∀ n, MeasurableSet (G n))
    (hbad : Tendsto (fun n => (ν n).real (G n)ᶜ) atTop (𝓝 0))
    (hactual : ∀ n, ((μ n).restrict (history n ⁻¹' G n)).map
      (fun ω => (history n ω, field n ω)) = ((ν n).restrict (G n)) ⊗ₘ κ n)
    (hsample : ∀ n, (((ν n).restrict (G n)).prod (χ n)).map
      (fun z => (z.1, sample n z)) = ((ν n).restrict (G n)) ⊗ₘ κ n)
    (rows : (n : ℕ) → Θ n × Z n → D n → E)
    (hr : ∀ n i, Measurable (fun z => rows n z i))
    (ρ : Measure E)
    (hrow : PseudoLipschitzTwoRowLimit (fun n => (ν n).prod (χ n))
      (fun n z => rows n (z.1, sample n z)) ρ) :
    PseudoLipschitzTwoRowLimit μ
      (fun n ω => rows n (history n ω, field n ω)) ρ := by
  apply pseudoLipschitzTwoRowLimit_of_restricted_map_eq μ
    (fun n => (ν n).prod (χ n))
    (fun n ω => rows n (history n ω, field n ω))
    (fun n z => rows n (z.1, sample n z))
    (fun n i => (hr n i).comp ((hh n).prodMk (hf n)))
    (fun n i => (hr n i).comp (measurable_fst.prodMk (hs n)))
    (fun n => history n ⁻¹' G n) (fun n => Prod.fst ⁻¹' G n)
    (fun n => hh n (hG n)) _ _ ρ hrow
  · intro n
    have hprod : ((ν n).restrict (G n)).prod (χ n) =
        ((ν n).prod (χ n)).restrict (Prod.fst ⁻¹' G n) := by
      simpa only [Measure.compProd_const] using
        history_restrict_compProd (ν n) (Kernel.const (Θ n) (χ n)) (G n) (hG n)
    have heq := (hactual n).trans (hsample n).symm
    have hm := congrArg (fun τ : Measure (Θ n × Z n) => τ.map (rows n)) heq
    rw [hprod] at hm
    simpa only [Measure.map_map (measurable_pi_lambda _ (hr n)) ((hh n).prodMk (hf n)),
      Measure.map_map (measurable_pi_lambda _ (hr n)) (measurable_fst.prodMk (hs n)),
      Function.comp_def] using hm
  · have heq (n : ℕ) : (μ n).real (history n ⁻¹' G n)ᶜ = (ν n).real (G n)ᶜ := by
      rw [← Set.preimage_compl, measureReal_def, ← Measure.map_apply (hh n) (hG n).compl,
        hhist n]
      rfl
    simpa only [heq] using hbad

end AmpLean
