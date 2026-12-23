import AmpLean.SourceMeanProbability
import AmpLean.SourceRegressionProbability
import AmpLean.FiniteSourceNormalProbability

/-! New-query conditional means converge to population history regression
under the preceding row-law moment inputs and the original good Gram event.
This is a conditional step, not the source row-law induction. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000
section PopulationMean
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem sourceCorrectedMean_population_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (q : (n : ℕ) → Ω n → Option R → D n → ℝ)
    (w : (n : ℕ) → Ω n → R × D n → ℝ)
    (Q : Option R → Option R → S → ℝ) (J : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))) (Q,J))
    (E : ℝ) (hW : ProbabilityLimit μ (fun n ω => ∑ ri, (w n ω ri)^2) E)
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
        sourceHistoryRegression (σ n) (sourceMomentRegression γ Q) (w n ω) i)^2) 0 := by
  have hQ := probabilityLimit_continuousAt μ _ (Q,J) hZ Prod.fst continuous_fst.continuousAt
  have hfinite := sourceCorrectedMean_finite_regression_probability_limit μ σ q w Q J hZ
    γ hK b hb hN C hC G hU hbad
  have hreg := sourceHistoryRegression_population_probability_limit μ σ q w Q hQ E hW γ hK
  apply probabilityLimit_zero_of_nonneg_le μ _
    (fun n ω => 2 * ((∑ i,
      (sourceCorrectedMean (σ n) (q n ω) γ (w n ω) b i -
        sourceHistoryRegression (σ n) (sourceNewRegression (σ n) (q n ω) γ) (w n ω) i)^2) +
      ∑ i, (sourceHistoryRegression (σ n) (sourceNewRegression (σ n) (q n ω) γ) (w n ω) i -
        sourceHistoryRegression (σ n) (sourceMomentRegression γ Q) (w n ω) i)^2))
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω
    exact vector_sq_error_triangle _ _ _
  · exact probabilityLimit_zero_const_mul μ _ (probabilityLimit_zero_add μ _ _ hfinite hreg) 2

theorem finiteSource_corrected_mean_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (D n)] {p : ℕ} (hp : 3 ≤ p)
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S)
    (F : (n : ℕ) → Ω n → Matrix (D n) (Option R) ℝ)
    (W : (n : ℕ) → Ω n → Matrix (D n) R ℝ)
    (Q : Option R → Option R → S → ℝ) (J : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l),
       sourceFieldCross (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l)
         (fun li => normalizedQueryMatrix (W n ω) li.2 li.1))) (Q,J))
    (E : ℝ) (hW : ProbabilityLimit μ (fun n ω =>
      ∑ li : R × D n, (normalizedQueryMatrix (W n ω) li.2 li.1)^2) E)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (lam : S → ℝ) (j : S → Option R → R → ℝ)
    (hident : sourceMomentReaction γ Q J = sourcePopulationReaction γ lam Q j)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (G : (n : ℕ) → Set (Ω n))
    (hGram : ∀ n ω, ω ∈ G n →
      (((Fintype.card (D n) : ℝ)⁻¹ • ((F n ω).transpose * F n ω) - a • 1).PosSemidef ∧
       (b • 1 - (Fintype.card (D n) : ℝ)⁻¹ • ((F n ω).transpose * F n ω)).PosSemidef))
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit μ (fun n ω => ∑ i,
      (sourceCorrectedMean (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l) γ
        (fun li => normalizedQueryMatrix (W n ω) li.2 li.1)
        (sourcePopulationReaction γ lam Q j) i -
      sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
        (fun li => normalizedQueryMatrix (W n ω) li.2 li.1) i)^2) 0 := by
  have hold : ∀ n ω, ω ∈ G n →
      let A : Matrix (D n) R ℝ := fun i r => F n ω i (some r)
      (((Fintype.card (D n) : ℝ)⁻¹ • (A.transpose * A) - a • 1).PosSemidef ∧
       (b • 1 - (Fintype.card (D n) : ℝ)⁻¹ • (A.transpose * A)).PosSemidef) := by
    intro n ω hg
    have hlo := (hGram n ω hg).1.submatrix some
    have hup := (hGram n ω hg).2.submatrix some
    constructor
    · convert hlo using 1 <;> ext r t <;>
        simp [Matrix.submatrix_apply, Matrix.one_apply, Matrix.mul_apply]
    · convert hup using 1 <;> ext r t <;>
        simp [Matrix.submatrix_apply, Matrix.one_apply, Matrix.mul_apply]
  have hn := finiteSource_normal_error_probability_limit hp μ σ F W Q J hZ
    γ γmin γmax hmin hγ hK lam j hident a b ha hab G hold hbad
  apply sourceCorrectedMean_population_probability_limit μ σ _ _ Q J hZ E hW
    γ hK _ hident hn
    ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2)
    _ G _ hbad
  · positivity
  · intro n ω hg
    simpa only [finiteSourceResponseCovariance, finiteSourceResponse_normalized] using
      (finiteSourceResponseCovariance_d3_operator_bounds hp (F n ω) a b ha hab
        (hGram n ω hg).1 (hGram n ω hg).2 (fun u => γ (σ n ∘ u))
          γmin γmax hmin (fun u => hγ (σ n ∘ u))).2

end PopulationMean
end AmpLean
