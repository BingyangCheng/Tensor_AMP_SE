import AmpLean.SourceConditionalMean
import AmpLean.ProbabilityProducts

/-! Replacing finite regression coefficients by their population values needs
the history-field second moment, separately from query overlaps. All energies
refer to the supplied arrays, which may already be normalized by sqrt(d). -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 800000
section RegressionProbability
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourceRegressionCoefficientEnergy (β β₀ : S → R → ℝ) : ℝ :=
  ∑ sr : S × R, (β sr.1 sr.2 - β₀ sr.1 sr.2)^2

theorem sourceHistoryRegression_energy_bound {D : Type*} [Fintype D] [DecidableEq D]
    (σ : D → S) (β β₀ : S → R → ℝ) (w : R × D → ℝ) :
    ∑ i, (sourceHistoryRegression σ β w i - sourceHistoryRegression σ β₀ w i)^2 ≤
      sourceRegressionCoefficientEnergy β β₀ * ∑ ri, (w ri)^2 := by
  have hb (s : S) : (∑ r, (β s r - β₀ s r)^2) ≤ sourceRegressionCoefficientEnergy β β₀ := by
    unfold sourceRegressionCoefficientEnergy
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun v _ => Finset.sum_nonneg (fun r _ =>
      sq_nonneg (β v r - β₀ v r)))
      (Finset.mem_univ s)
  calc
    _ ≤ ∑ i : D, sourceRegressionCoefficientEnergy β β₀ * ∑ r, (w (r,i))^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have he : sourceHistoryRegression σ β w i - sourceHistoryRegression σ β₀ w i =
          ∑ r, (β (σ i) r - β₀ (σ i) r) * w (r,i) := by
        simp only [sourceHistoryRegression, sub_mul, Finset.sum_sub_distrib]
      rw [he]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r => β (σ i) r - β₀ (σ i) r) (fun r => w (r,i))).trans
          (mul_le_mul_of_nonneg_right (hb (σ i)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

theorem continuous_sourceRegressionCoefficientEnergy (β₀ : S → R → ℝ) :
    Continuous (fun β => sourceRegressionCoefficientEnergy β β₀) := by
  unfold sourceRegressionCoefficientEnergy
  fun_prop

theorem sourceFieldEnergy_normalized {D : Type*} [Fintype D] [DecidableEq D]
    (W : Matrix D R ℝ) :
    (∑ ri : R × D, (normalizedQueryMatrix W ri.2 ri.1)^2) =
      (Fintype.card D : ℝ)⁻¹ * ∑ i, ∑ r, (W i r)^2 := by
  simp only [normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sourceHistoryRegression_population_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (q : (n : ℕ) → Ω n → Option R → D n → ℝ)
    (w : (n : ℕ) → Ω n → R × D n → ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit μ (fun n ω => speciesQueryOverlap (σ n) (q n ω)) Q)
    (E : ℝ) (hW : ProbabilityLimit μ (fun n ω => ∑ ri, (w n ω ri)^2) E)
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => ∑ i,
      (sourceHistoryRegression (σ n) (sourceNewRegression (σ n) (q n ω) γ) (w n ω) i -
        sourceHistoryRegression (σ n) (sourceMomentRegression γ Q) (w n ω) i)^2) 0 := by
  have he : ContinuousAt (fun V => sourceRegressionCoefficientEnergy
      (sourceMomentRegression γ V) (sourceMomentRegression γ Q)) Q := by
    unfold sourceRegressionCoefficientEnergy
    apply tendsto_finset_sum
    intro sr hsr
    exact (((continuous_apply sr.2).continuousAt.comp
      (continuousAt_sourceMomentRegression γ Q sr.1 (hK sr.1))).sub continuousAt_const).pow 2
  have hf : ContinuousAt (fun Z : (Option R → Option R → S → ℝ) × ℝ =>
      sourceRegressionCoefficientEnergy (sourceMomentRegression γ Z.1)
        (sourceMomentRegression γ Q) * Z.2) (Q,E) :=
    (ContinuousAt.comp
      (f := fun Z : (Option R → Option R → S → ℝ) × ℝ => Z.1)
      (x := (Q,E)) he continuous_fst.continuousAt).mul
        (continuous_snd.continuousAt (x := (Q,E)))
  have hc := probabilityLimit_continuousAt μ _ (Q,E)
    (probabilityLimit_prod μ _ _ Q E hQ hW)
    (fun Z => sourceRegressionCoefficientEnergy (sourceMomentRegression γ Z.1)
      (sourceMomentRegression γ Q) * Z.2) hf
  have hzero : sourceRegressionCoefficientEnergy (sourceMomentRegression γ Q)
      (sourceMomentRegression γ Q) * E = 0 := by
    simp [sourceRegressionCoefficientEnergy]
  dsimp only at hc
  rw [hzero] at hc
  apply probabilityLimit_zero_of_nonneg_le μ _
    (fun n ω => sourceRegressionCoefficientEnergy
      (sourceMomentRegression γ (speciesQueryOverlap (σ n) (q n ω)))
      (sourceMomentRegression γ Q) * ∑ ri, (w n ω ri)^2)
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω
    simpa only [sourceNewRegression_eq_moments] using sourceHistoryRegression_energy_bound
      (σ n) (sourceNewRegression (σ n) (q n ω) γ) (sourceMomentRegression γ Q) (w n ω)
  · exact hc

end RegressionProbability
end AmpLean
