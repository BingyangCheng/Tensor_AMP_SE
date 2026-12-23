import AmpLean.SourceStepKernel
import AmpLean.SourcePopulationMean
import AmpLean.ProbabilityHistoryLift

/-! The mean and innovation comparisons are now on one history/Gaussian
product law. The population comparison retains the observed history through
its regression mean; it does not replace that history by independent rows. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000
section StepCoupling
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {Θ D : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
  [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]

theorem source_normalized_step_probability_limit {p : ℕ} (hp : 3 ≤ p)
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (hF : ∀ n, Measurable (F n)) (m r : (n : ℕ) → Θ n → D n → ℝ)
    (hmean : ProbabilityLimit ν (fun n θ => ∑ i, (m n θ i - r n θ i)^2) 0)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r)) Q)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n))) (fun n z =>
      ∑ i, (sourceNormalizedFieldSample (σ n)
          (fun r i => normalizedQueryMatrix (F n z.1) i r) γ (m n z.1) z.2 i -
        normalizedAffineSample (r n z.1) (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0 := by
  have hM := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) _ 0 hmean
  have hN := source_root_population_noise_probability_limit hp ν σ F hF a b ha hab
    γ γmin γmax hmin hγ Q hQ hK hdim hbad
  exact normalizedAffineSample_probability_limit
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n z => m n z.1) (fun n z => r n z.1)
    (fun n z => sourceRootNoise (σ n)
      (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2)
    (fun n z => sourcePopulationNoise (σ n) γ Q z.2) hM hN

theorem finite_source_step_probability_limit {p : ℕ} (hp : 3 ≤ p)
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S)
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ) (hF : ∀ n, Measurable (F n))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (Q : Option R → Option R → S → ℝ) (J : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit ν (fun n θ =>
      (speciesQueryOverlap (σ n) (fun l i => normalizedQueryMatrix (F n θ) i l),
       sourceFieldCross (σ n) (fun l i => normalizedQueryMatrix (F n θ) i l)
         (fun li => normalizedQueryMatrix (W n θ) li.2 li.1))) (Q,J))
    (E : ℝ) (hW : ProbabilityLimit ν (fun n θ =>
      ∑ li : R × D n, (normalizedQueryMatrix (W n θ) li.2 li.1)^2) E)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (lam : S → ℝ) (j : S → Option R → R → ℝ)
    (hident : sourceMomentReaction γ Q J = sourcePopulationReaction γ lam Q j)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n))) (fun n z =>
      ∑ i, (sourceNormalizedFieldSample (σ n)
        (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
        (sourceCorrectedMean (σ n) (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1)
          (sourcePopulationReaction γ lam Q j)) z.2 i -
        normalizedAffineSample
          (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
            (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
          (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0 := by
  have hm := finiteSource_corrected_mean_probability_limit hp ν σ F W Q J hZ E hW
    γ γmin γmax hmin hγ hK lam j hident a b ha hab
    (fun n => sourceQueryGramEvent (F n) a b) (fun _ _ hg => hg) hbad
  have hQ := probabilityLimit_continuousAt ν _ (Q,J) hZ Prod.fst continuous_fst.continuousAt
  exact source_normalized_step_probability_limit hp ν σ F hF _ _ hm a b ha hab
    γ γmin γmax hmin hγ Q hQ hK hdim hbad

end StepCoupling
end AmpLean
