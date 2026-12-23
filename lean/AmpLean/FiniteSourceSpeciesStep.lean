import AmpLean.SourceSpeciesRows
import AmpLean.SourceStepCoupling

/-! A within-species BL row-law update for the actual normalized source-field
sampler. The field comparison is obtained from the finite source matrices,
not assumed as a new L2-error premise. The chronological moment induction,
high-probability Gram event, and identification of the old row law remain inputs. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem finite_source_species_row_step {Θ D : ℕ → Type*} {R S A : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (H : (n : ℕ) → Θ n → {i : D n // σ n i = s} → A)
    (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure A) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (V : A → R → ℝ) (L : ℝ≥0) (hV : LipschitzWith L V)
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ) (hF : ∀ n, Measurable (F n))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hWrow : ∀ n θ (i : {i : D n // σ n i = s}) r, W n θ i r = V (H n θ i) r)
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
    BoundedLipschitzRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z (i : {i : D n // σ n i = s}) => (H n z.1 i,
        Real.sqrt (Fintype.card (D n)) * sourceNormalizedFieldSample (σ n)
          (fun l k => normalizedQueryMatrix (F n z.1) k l) γ
          (sourceCorrectedMean (σ n) (fun l k => normalizedQueryMatrix (F n z.1) k l) γ
            (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1)
            (sourcePopulationReaction γ lam Q j)) z.2 i))
      ((ρ.prod (gaussianReal 0 1)).map (fun z : A×ℝ =>
        (z.1,gaussianRegressionRow (sourceMomentRegression γ Q s)
          (Real.sqrt (sourceMomentVariance γ Q s)) (V z.1,z.2)))) := by
  exact source_species_coupled_row_limit ν σ s H hH ρ hrow V L hV W hWrow γ Q
    (lam s) hlam hprop hdim _
    (finite_source_step_probability_limit hp ν σ F hF W Q J hZ energy hWenergy
      γ γmin γmax hmin hγ hK lam j hident a b ha hab hdim hbad)

end AmpLean
