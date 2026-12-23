import AmpLean.SourceCausalKernel
import AmpLean.FiniteSourceRowTransfer

/-! The shared tensor and causal reaction table determine the conditional
kernel for this PL(2) transfer. `SourceCausalGaussianStep` supplies the sampler
row limit and the vanishing probability of the exceptional event from the
preceding row law and source assumptions. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem source_causal_pseudoLipschitzTwoRowLimit
    {Ω : ℕ → Type*} {Θ D : ℕ → Type} {I : ℕ → Type*} {S : Type}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (I n)] [Fintype S] [DecidableEq S]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (f : (n t : ℕ) → GaussianHistory (Θ n) (D n) t → D n → ℝ)
    (hf : ∀ n t, Measurable (f n t)) (σ : (n : ℕ) → D n → S)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    {p : ℕ} (hp : 3 ≤ p) (γ : (Fin p → S) → ℝ)
    (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (e : (n : ℕ) → Ω n → Θ n) (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ)
    (he : ∀ n, Measurable (e n)) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hind : ∀ n, IndepFun (e n) (G n) (μ n))
    (T : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (rows : (n : ℕ) → GaussianHistory (Θ n) (D n) T × (D n → ℝ) → I n → E)
    (hr : ∀ n i, Measurable (fun z => rows n z i)) (ρ : Measure E) :
    let c := fun n => sourceCausalReaction (f n) (σ n) β
    let fr := fun n => sourceCausalReactionQueries (f n) (σ n) β
    let H := fun n t => gaussianObservedHistory
      (sourceCausalQueries (fr n) (fun u => γ (σ n ∘ u))) (e n) (G n) t
    let F := fun n => sourceCausalQueryMatrix (fr n) T
    let W := fun n => sourceCausalCorrectedRows (f n) (σ n) β T
    let q := fun n θ r i => normalizedQueryMatrix (F n θ) i r
    let w := fun n θ (ri : GaussianStackIndex Unit T × D n) =>
      normalizedQueryMatrix (W n θ) ri.2 ri.1
    let m := fun n θ => sourceCorrectedMean (σ n) (q n θ) γ (w n θ)
      (sourceCausalReactionCoefficients β T)
    Tendsto (fun n => ((μ n).map (H n T)).real (sourceQueryGramEvent (F n) a b)ᶜ)
      atTop (𝓝 0) →
    PseudoLipschitzTwoRowLimit
      (fun n => ((μ n).map (H n T)).prod (standardGaussianVector (D n)))
      (fun n z => rows n (z.1, sourceNormalizedFieldSample (σ n) (q n z.1) γ (m n z.1) z.2)) ρ →
    PseudoLipschitzTwoRowLimit μ
      (fun n ω => rows n (H n T ω, fun i => (Real.sqrt (Fintype.card (D n) : ℝ))⁻¹ *
        (rawToCorrected (c n) (T + 1) (H n (T + 1) ω)).2 i)) ρ := by
  dsimp only
  intro hbad hrow
  let c := fun n => sourceCausalReaction (f n) (σ n) β
  let fr := fun n => sourceCausalReactionQueries (f n) (σ n) β
  let H := fun n t => gaussianObservedHistory
    (sourceCausalQueries (fr n) (fun u => γ (σ n ∘ u))) (e n) (G n) t
  let field := fun n ω i => (Real.sqrt (Fintype.card (D n) : ℝ))⁻¹ *
    (rawToCorrected (c n) (T + 1) (H n (T + 1) ω)).2 i
  have hc : ∀ n t, Measurable (c n t) := fun n =>
    measurable_sourceCausalReaction (f n) (σ n) β (hf n)
  have hfr : ∀ n t, Measurable (fr n t) := fun n =>
    measurable_sourceCausalReactionQueries (f n) (σ n) β (hf n)
  have hh : ∀ n t, Measurable (H n t) := fun n t =>
    measurable_gaussianObservedHistory _
      (measurable_sourceCausalQueries (fr n) (hfr n) _) (e n) (G n) (he n) (hG n) t
  have hfield : ∀ n, Measurable (field n) := by
    intro n
    have h := measurable_snd.comp
      ((measurable_rawToCorrected (c n) (hc n) (T + 1)).comp (hh n (T + 1)))
    exact measurable_pi_lambda _ (fun i => measurable_const.mul
      ((measurable_pi_apply i).comp h))
  apply finite_source_pseudoLipschitzTwoRowLimit_of_local_kernel hp μ
    (fun n => (μ n).map (H n T)) (fun n => H n T) field
    (fun n => hh n T) hfield (fun n => rfl) σ
    (fun n => sourceCausalQueryMatrix (fr n) T)
    (fun n => measurable_sourceCausalQueryMatrix (fr n) (hfr n) T)
    (fun n => sourceCausalCorrectedRows (f n) (σ n) β T)
    (fun n => measurable_sourceCausalCorrectedRows (f n) (σ n) β (hf n) T)
    γ γmin γmax hmin hγ (sourceCausalReactionCoefficients β T)
    a b ha hab hbad rows hr ρ _ hrow
  intro n
  exact source_causal_reaction_local_kernel (f n) (σ n) (hf n) β hp γ
    γmin γmax hmin hγ (μ n) (e n) (G n) (he n) (hG n)
    (hnoise n) (hind n) T a b ha hab

end AmpLean
