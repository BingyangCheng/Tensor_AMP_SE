import AmpLean.SourceSpeciesMoments
import AmpLean.SourceVarianceLimit
import AmpLean.SourceStepCoupling

/-! The actual finite source sampler inherits species second and cross moments.
Its L2 comparison and the sign of the limiting innovation variance are proved
from the stated source inputs, rather than added as separate assumptions. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000

theorem finite_source_species_moment_step {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ) (hF : ∀ n, Measurable (F n))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hW : ∀ n (i : {i : D n // σ n i = s}) r, Measurable (fun θ => W n θ i r))
    (C : R → R → ℝ)
    (hC : ProbabilityLimit ν (fun n θ r q => finiteRowAverage
      (fun i : {i : D n // σ n i = s} => W n θ i r * W n θ i q)) C)
    (Q : Option R → Option R → S → ℝ) (J : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit ν (fun n θ =>
      (speciesQueryOverlap (σ n) (fun l i => normalizedQueryMatrix (F n θ) i l),
       sourceFieldCross (σ n) (fun l i => normalizedQueryMatrix (F n θ) i l)
         (fun li => normalizedQueryMatrix (W n θ) li.2 li.1))) (Q,J))
    (energy : ℝ) (hWenergy : ProbabilityLimit ν (fun n θ =>
      ∑ li : R × D n, (normalizedQueryMatrix (W n θ) li.2 li.1)^2) energy)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax) (hK : ∀ v, IsUnit (sourceMomentKernel γ Q v))
    (lam : S → ℝ) (hlam : 0 < lam s)
    (hprop : Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (j : S → Option R → R → ℝ)
    (hident : sourceMomentReaction γ Q J = sourcePopulationReaction γ lam Q j)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0)) :
    let X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ := fun n z =>
      sourceNormalizedFieldSample (σ n) (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
        (sourceCorrectedMean (σ n) (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1)
          (sourcePopulationReaction γ lam Q j)) z.2
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        (Real.sqrt (Fintype.card (D n)) * X n z i)^2))
      ((∑ r, ∑ q, (sourceMomentRegression γ Q s r * sourceMomentRegression γ Q s q) * C r q)
        + sourceMomentVariance γ Q s) ∧
    ∀ r₀ : R, ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        W n z.1 i r₀ * (Real.sqrt (Fintype.card (D n)) * X n z i)))
      (∑ r, sourceMomentRegression γ Q s r * C r₀ r) := by
  dsimp only
  have herr := finite_source_step_probability_limit hp ν σ F hF W Q J hZ energy hWenergy
    γ γmin γmax hmin hγ hK lam j hident a b ha hab hdim hbad
  have hQ := probabilityLimit_continuousAt ν _ (Q,J) hZ Prod.fst continuous_fst.continuousAt
  have hv := sourceMomentVariance_nonneg_of_probability_limit ν σ s
    (fun n θ l i => normalizedQueryMatrix (F n θ) i l) γ Q hQ hK
  constructor
  · exact source_species_coupled_second_moment ν σ s W hW C hC γ Q hv
      (lam s) hlam hprop hdim _ herr
  · intro r₀
    exact source_species_coupled_cross_moment ν σ s W hW C hC γ Q r₀
      (lam s) hlam hprop hdim _ herr

end AmpLean
