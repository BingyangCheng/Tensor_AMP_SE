import AmpLean.SourceReactionProbability
import AmpLean.SourceInverseEnergy

/-! Joint moment convergence and a high-probability lower bound on the
response covariance imply convergence in probability of the normal-equation
error. `FiniteSourceNormalProbability` obtains the lower bound from Lemma D.3
on the query Gram event. `SourcePL2Comparison` derives the moment and Gram inputs. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000
section NormalProbability
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourceNormalError {D : Type*} [Fintype D] [DecidableEq D]
    {p : ℕ} (σ : D → S) (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (w : R × D → ℝ) (b : Option R → R → S → ℝ) : R × D → ℝ :=
  (sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec
    (w + fun li => sourceReactionVector σ q b (some li.1) li.2) -
  (sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec w

theorem sourceNormalError_population_energy_bound {D : Type*} [Fintype D] [DecidableEq D]
    {p : ℕ} (σ : D → S) (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (w : R × D → ℝ) (a : ℝ) (ha : 0 < a)
    (hM : (sourceResponseCovariance (fun r => q (some r)) (fun u => γ (σ ∘ u)) - a • 1).PosSemidef)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s))
    (lam : S → ℝ) (Q : Option R → Option R → S → ℝ) (j : S → Option R → R → ℝ) :
    ∑ li, (sourceNormalError σ q γ w (sourcePopulationReaction γ lam Q j) li)^2 ≤
      (a^2)⁻¹ * ((Fintype.card R : ℝ) * sourceReactionErrorControl γ
        (speciesQueryOverlap σ q, sourceFieldCross σ q w) (sourcePopulationReaction γ lam Q j)) := by
  have hu := (matrix_posDef_of_positive_lower_bound _ a ha hM).isUnit
  unfold sourceNormalError
  rw [source_population_normal_equation_residual σ q γ w hK hu lam Q j]
  apply le_trans (matrix_inverse_energy_of_lower_bound _ a ha hM _)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg a))
  have he := sourceReactionStack_moment_bound σ q
    (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w))
    (sourcePopulationReaction γ lam Q j)
  simpa only [sub_sq_comm] using he

theorem sourceNormalError_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (q : (n : ℕ) → Ω n → Option R → D n → ℝ)
    (w : (n : ℕ) → Ω n → R × D n → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))) (Q,C))
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (lam : S → ℝ) (j : S → Option R → R → ℝ)
    (hident : sourceMomentReaction γ Q C = sourcePopulationReaction γ lam Q j)
    (a : ℝ) (ha : 0 < a) (G : (n : ℕ) → Set (Ω n))
    (hM : ∀ n ω, ω ∈ G n →
      (sourceResponseCovariance (fun r => q n ω (some r)) (fun u => γ (σ n ∘ u)) - a • 1).PosSemidef)
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit μ (fun n ω => ∑ li : R × D n,
      (sourceNormalError (σ n) (q n ω) γ (w n ω) (sourcePopulationReaction γ lam Q j) li)^2) 0 := by
  let H : (n : ℕ) → Set (Ω n) := fun n =>
    {ω | ∀ s, IsUnit (sourceMomentKernel γ (speciesQueryOverlap (σ n) (q n ω)) s)}
  have hQ := probabilityLimit_continuousAt μ _ (Q,C) hZ Prod.fst continuous_fst.continuousAt
  have hH : Tendsto (fun n => (μ n).real (H n)ᶜ) atTop (𝓝 0) :=
    sourceMoment_singular_probability_tendsto μ _ Q hQ γ hK
  have hc := sourceReactionErrorControl_probability_limit μ _ Q C hZ γ hK
  rw [hident] at hc
  apply probabilityLimit_zero_of_local_bound μ _
    (fun n ω => (a^2)⁻¹ * ((Fintype.card R : ℝ) * sourceReactionErrorControl γ
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))
      (sourcePopulationReaction γ lam Q j))) (fun n => G n ∩ H n)
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω hg
    apply sourceNormalError_population_energy_bound (σ n) (q n ω) γ (w n ω) a ha
      (hM n ω hg.1) _ lam Q j
    simpa only [sourceHistoryKernel_eq_moments] using hg.2
  · exact probabilityLimit_zero_const_mul μ _
      (probabilityLimit_zero_const_mul μ _ hc _) _
  · exact probability_vanishing_complement_inter μ G H hbad hH

end NormalProbability
end AmpLean
