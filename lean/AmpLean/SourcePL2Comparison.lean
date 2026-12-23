import AmpLean.SourceKernelCoercivity
import AmpLean.SourceStepCoupling

/-! The preceding PL(2) row law supplies moment limits, high-probability Gram
bounds and population kernel inverses on the product of the history law and
independent Gaussian noise. `SourceGaussianPL2Comparison` identifies the reaction.
`SourceCausalGaussianStep` transfers the comparison to the chronological path. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem source_kernels_posDef_of_pl2
    {Θ D : ℕ → Type*} {R S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Nonempty S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    {p : ℕ} (hp : 2 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (φ : (s : S) → Option R → E s → ℝ) (Lφ : S → Option R → ℝ≥0)
    (hφ : ∀ s t, LipschitzWith (Lφ s t) (φ s t))
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) t, F n θ i t = φ s t (H s n θ i))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hP : ∀ s, Matrix.PosDef (fun t u => ∫ x, φ s t x*φ s u x ∂ρ s))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    let Q : Option R → Option R → S → ℝ := fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂ρ s
    ∀ s, (sourceFullMomentKernel γ Q s).PosDef ∧ (sourceMomentKernel γ Q s).PosDef := by
  dsimp only
  exact source_kernels_posDef_of_query_gram hp ν σ F _
    (normalized_species_matrix_moments_of_pl2 ν σ H ρ hrow φ φ Lφ Lφ hφ hφ
      F F hF hF lam hprop)
    (source_weighted_gram_posDef lam hlam _ hP) γ γmin γmax hmin hγ

theorem finite_source_step_of_pl2
    {Θ D : ℕ → Type*} {R S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Nonempty S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (φ : (s : S) → Option R → E s → ℝ) (ψ : (s : S) → R → E s → ℝ)
    (Lφ : S → Option R → ℝ≥0) (Lψ : S → R → ℝ≥0)
    (hφ : ∀ s t, LipschitzWith (Lφ s t) (φ s t))
    (hψ : ∀ s u, LipschitzWith (Lψ s u) (ψ s u))
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ) (hFm : ∀ n, Measurable (F n))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) t, F n θ i t = φ s t (H s n θ i))
    (hW : ∀ s n θ (i : {i : D n // σ n i = s}) u, W n θ i u = ψ s u (H s n θ i))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hP : ∀ s, Matrix.PosDef (fun t u => ∫ x, φ s t x*φ s u x ∂ρ s))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax)
    (j : S → Option R → R → ℝ)
    (hident : sourceMomentReaction γ
        (fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂ρ s)
        (fun s t u => lam s * ∫ x, φ s t x*ψ s u x ∂ρ s) =
      sourcePopulationReaction γ lam (fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂ρ s) j)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    let Q : Option R → Option R → S → ℝ := fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂ρ s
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
  dsimp only
  let s₀ : S := Classical.choice inferInstance
  letI : ∀ n, Nonempty (D n) := fun n =>
    (inferInstance : Nonempty {i : D n // σ n i = s₀}).map Subtype.val
  have hZ := source_query_moments_of_pl2 ν σ H ρ hrow φ ψ Lφ Lψ hφ hψ
    F W hF hW lam hprop
  have henergy := source_field_energy_limit_of_pl2 ν σ H ρ hrow ψ Lψ hψ W hW lam hprop
  obtain ⟨a,b,ha,hab,hbad⟩ := source_query_gram_event_of_pl2 ν σ H ρ hrow
    φ Lφ hφ F hF lam hlam hprop hP
  have hK := source_kernels_posDef_of_pl2 (by omega : 2 ≤ p) ν σ H ρ hrow
    φ Lφ hφ F hF lam hlam hprop hP γ γmin γmax hmin hγ
  exact finite_source_step_probability_limit hp ν σ F hFm W _ _ hZ _ henergy
    γ γmin γmax hmin hγ (fun s => (hK s).2.isUnit) lam j hident a b ha hab hdim hbad

end AmpLean
