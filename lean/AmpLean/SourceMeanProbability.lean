import AmpLean.SourceConditionalMean
import AmpLean.SourceCrossEnergy
import AmpLean.ProbabilityProducts

/-! Conditional-mean error relative to finite Gaussian-history regression.
Moment convergence and the good enlarged-Gram event remain induction inputs. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000

theorem vector_sq_error_triangle {D : Type*} [Fintype D]
    (x y z : D → ℝ) :
    ∑ i, (x i - z i)^2 ≤ 2 * ((∑ i, (x i - y i)^2) + ∑ i, (y i - z i)^2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [sq_nonneg (x i - 2 * y i + z i)]

section MeanProbability
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem sourceCorrectedMean_energy_bound {D : Type*} [Fintype D] [DecidableEq D]
    {p : ℕ} (σ : D → S) (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (w : R × D → ℝ) (b : Option R → R → S → ℝ)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s)) (C : ℝ) (hC : 0 ≤ C)
    (hU : (C • (1 : Matrix (Option R × D) (Option R × D) ℝ) -
      sourceResponseCovariance q (fun u => γ (σ ∘ u))).PosSemidef) :
    ∑ i, (sourceCorrectedMean σ q γ w b i -
      sourceHistoryRegression σ (sourceNewRegression σ q γ) w i)^2 ≤
      2 * (C^2 * (∑ ri, (sourceNormalError σ q γ w b ri)^2) +
        sourceReactionErrorControl γ (speciesQueryOverlap σ q,sourceFieldCross σ q w) b) := by
  have he := sourceCorrectedMean_error_identity σ q γ w b hK
  have hc := sourceNewCross_energy_upper q (fun u => γ (σ ∘ u)) C hC hU
    (sourceNormalError σ q γ w b)
  have hr := sourceReactionVector_moment_bound σ q
    (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) b none
  have hsum : (∑ i, (sourceCorrectedMean σ q γ w b i -
      sourceHistoryRegression σ (sourceNewRegression σ q γ) w i)^2) ≤
      2 * ((∑ i, ((sourceNewCross q (fun u => γ (σ ∘ u))).transpose.mulVec
          (sourceNormalError σ q γ w b) i)^2) +
        ∑ i, (sourceReactionVector σ q
          (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) none i -
            sourceReactionVector σ q b none i)^2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi := congrFun he i
    simp only [Pi.sub_apply, Pi.add_apply] at hi
    rw [hi]
    nlinarith [sq_nonneg ((sourceNewCross q (fun u => γ (σ ∘ u))).transpose.mulVec
      (sourceNormalError σ q γ w b) i -
      (sourceReactionVector σ q
        (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) none i -
        sourceReactionVector σ q b none i))]
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add hc hr) (by norm_num))

theorem sourceCorrectedMean_finite_regression_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (q : (n : ℕ) → Ω n → Option R → D n → ℝ)
    (w : (n : ℕ) → Ω n → R × D n → ℝ)
    (Q : Option R → Option R → S → ℝ) (J : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))) (Q,J))
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (b : Option R → R → S → ℝ) (hb : sourceMomentReaction γ Q J = b)
    (hN : ProbabilityLimit μ (fun n ω =>
      ∑ ri, (sourceNormalError (σ n) (q n ω) γ (w n ω) b ri)^2) 0)
    (C : ℝ) (hC : 0 ≤ C) (G : (n : ℕ) → Set (Ω n))
    (hU : ∀ n ω, ω ∈ G n →
      (C • (1 : Matrix (Option R × D n) (Option R × D n) ℝ) -
        sourceResponseCovariance (q n ω) (fun u => γ (σ n ∘ u))).PosSemidef)
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit μ (fun n ω => ∑ i,
      (sourceCorrectedMean (σ n) (q n ω) γ (w n ω) b i -
        sourceHistoryRegression (σ n) (sourceNewRegression (σ n) (q n ω) γ) (w n ω) i)^2) 0 := by
  let H : (n : ℕ) → Set (Ω n) := fun n =>
    {ω | ∀ s, IsUnit (sourceMomentKernel γ (speciesQueryOverlap (σ n) (q n ω)) s)}
  have hQ := probabilityLimit_continuousAt μ _ (Q,J) hZ Prod.fst continuous_fst.continuousAt
  have hH : Tendsto (fun n => (μ n).real (H n)ᶜ) atTop (𝓝 0) :=
    sourceMoment_singular_probability_tendsto μ _ Q hQ γ hK
  have hr := sourceReactionErrorControl_probability_limit μ _ Q J hZ γ hK
  rw [hb] at hr
  apply probabilityLimit_zero_of_local_bound μ _
    (fun n ω => 2 * (C^2 * (∑ ri,
      (sourceNormalError (σ n) (q n ω) γ (w n ω) b ri)^2) +
        sourceReactionErrorControl γ
          (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω)) b))
    (fun n => G n ∩ H n)
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω hg
    apply sourceCorrectedMean_energy_bound (σ n) (q n ω) γ (w n ω) b _ C hC (hU n ω hg.1)
    simpa only [sourceHistoryKernel_eq_moments] using hg.2
  · exact probabilityLimit_zero_const_mul μ _
      (probabilityLimit_zero_add μ _ _ (probabilityLimit_zero_const_mul μ _ hN _) hr) 2
  · exact probability_vanishing_complement_inter μ G H hbad hH

end MeanProbability
end AmpLean
