import AmpLean.SourceStepKernel

/-! The normalized source-field marginal under the original query-Gram event.
The old response inverse is derived from D.3, not postulated separately. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 800000
section FiniteStepKernel
variable {Θ D R S : Type*} [MeasurableSpace Θ]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem finite_source_normalized_field_joint_law {p : ℕ} (hp : 3 ≤ p)
    (ν : Measure Θ) [IsFiniteMeasure ν] (σ : D → S)
    (F : Θ → Matrix D (Option R) ℝ) (hF : Measurable F)
    (W : Θ → Matrix D R ℝ) (hW : Measurable W)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (b : Option R → R → S → ℝ) (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
    let q := fun θ r i => normalizedQueryMatrix (F θ) i r
    let w := fun θ (ri : R × D) => normalizedQueryMatrix (W θ) ri.2 ri.1
    let m := fun θ => sourceCorrectedMean σ (q θ) γ (w θ) b
    ∃ hq : Measurable q, ∃ hm : Measurable m,
      ((ν.restrict (sourceQueryGramEvent F a c)).prod (standardGaussianVector D)).map
        (fun z => (z.1,sourceNormalizedFieldSample σ (q z.1) γ (m z.1) z.2)) =
          (ν.restrict (sourceQueryGramEvent F a c)) ⊗ₘ
            sourceNormalizedFieldKernel σ q hq γ m hm := by
  dsimp only
  let q := fun θ r i => normalizedQueryMatrix (F θ) i r
  let w := fun θ (ri : R × D) => normalizedQueryMatrix (W θ) ri.2 ri.1
  have hq : Measurable q := measurable_normalizedHistoryQueries F hF
  have hw : Measurable w := by
    have h := measurable_normalizedHistoryQueries W hW
    exact measurable_pi_lambda _ (fun ri => (measurable_pi_apply ri.2).comp
      ((measurable_pi_apply ri.1).comp h))
  have hm := measurable_sourceCorrectedMean σ q hq γ w hw b
  refine ⟨hq, hm, source_normalized_field_joint_law ν σ q hq γ _ hm
    (sourceQueryGramEvent F a c) (measurableSet_sourceQueryGramEvent F hF a c) ?_⟩
  intro θ hθ
  have hGram :
      ((Fintype.card D : ℝ)⁻¹ • ((F θ).transpose * F θ) - a • 1).PosSemidef ∧
      (c • 1 - (Fintype.card D : ℝ)⁻¹ • ((F θ).transpose * F θ)).PosSemidef := hθ
  let Fold : Matrix D R ℝ := fun i r => F θ i (some r)
  have hLo : ((Fintype.card D : ℝ)⁻¹ • (Fold.transpose * Fold) - a • 1).PosSemidef := by
    have h := hGram.1.submatrix some
    convert h using 1 <;> ext r t <;>
      simp [Fold, Matrix.submatrix_apply, Matrix.one_apply, Matrix.mul_apply]
  have hUp : (c • 1 - (Fintype.card D : ℝ)⁻¹ • (Fold.transpose * Fold)).PosSemidef := by
    have h := hGram.2.submatrix some
    convert h using 1 <;> ext r t <;>
      simp [Fold, Matrix.submatrix_apply, Matrix.one_apply, Matrix.mul_apply]
  have hM := (finiteSourceResponseCovariance_posDef hp Fold a c ha hac hLo hUp
    (fun u => γ (σ ∘ u)) γmin γmax hmin (fun u => hγ _)).isUnit
  simpa only [finiteSourceResponseCovariance, finiteSourceResponse_normalized] using hM

end FiniteStepKernel
end AmpLean
