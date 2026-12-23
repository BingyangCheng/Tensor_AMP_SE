import AmpLean.MeasurableSourceInnovation

/-! The finite-configuration source comparison integrated over a measurable
random query history. `SourceQueryGram` shows that the required Gram event
has probability tending to one under the preceding row law and positive
definiteness of the limiting query Gram. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section SourceHistoryCoupling
variable {Θ D R S : Type*} [MeasurableSpace Θ]
  [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem measurable_normalizedHistoryQueries
    (F : Θ → Matrix D R ℝ) (hF : Measurable F) :
    Measurable (fun θ => fun r i => normalizedQueryMatrix (F θ) i r) := by
  unfold normalizedQueryMatrix
  exact measurable_pi_lambda _ (fun r => measurable_pi_lambda _ (fun i =>
    measurable_const.mul ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hF))))

def sourceQueryGramEvent (F : Θ → Matrix D R ℝ) (a b : ℝ) : Set Θ :=
  {θ | ((Fintype.card D : ℝ)⁻¹ • ((F θ).transpose * F θ) - a • (1 : Matrix R R ℝ)).PosSemidef ∧
    (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • ((F θ).transpose * F θ)).PosSemidef}

theorem measurableSet_sourceQueryGramEvent (F : Θ → Matrix D R ℝ)
    (hF : Measurable F) (a b : ℝ) : MeasurableSet (sourceQueryGramEvent F a b) := by
  have hg := measurable_matrix_product _ _ (measurable_matrix_transpose F hF) hF
  exact ((isClosed_matrix_posSemidef (D := R)).measurableSet.preimage
    ((measurable_const.smul hg).sub measurable_const)).inter
      ((isClosed_matrix_posSemidef (D := R)).measurableSet.preimage
        (measurable_const.sub (measurable_const.smul hg)))

noncomputable def sourceHistoryInnovationKernel {p : ℕ}
    (σ : D → S) (F : Θ → Matrix D (Option R) ℝ) (hF : Measurable F)
    (γ : (Fin p → S) → ℝ) : Kernel Θ ((D → ℝ) × (D → ℝ)) :=
  psdHistoryCouplingKernel
    (fun θ => sourceInnovationCovariance (fun r i => normalizedQueryMatrix (F θ) i r)
      (fun w => γ (σ ∘ w)))
    (fun θ => Matrix.diagonal (fun i => sourceInnovationVariance σ
      (fun r i => normalizedQueryMatrix (F θ) i r) γ (σ i)))
    (measurable_sourceInnovationCovariance _ (measurable_normalizedHistoryQueries F hF) _)
    (measurable_sourceInnovationDiagonal σ _ (measurable_normalizedHistoryQueries F hF) γ)

instance {p : ℕ} (σ : D → S) (F : Θ → Matrix D (Option R) ℝ)
    (hF : Measurable F) (γ : (Fin p → S) → ℝ) :
    IsMarkovKernel (sourceHistoryInnovationKernel σ F hF γ) := by
  unfold sourceHistoryInnovationKernel
  infer_instance

/-- The history-integrated error bound uses the actual source covariance and
species Schur variances, with no spectral condition outside the good event. -/
theorem source_history_innovation_tail [Nonempty D] {p : ℕ} (hp : 3 ≤ p)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (σ : D → S)
    (F : Θ → Matrix D (Option R) ℝ) (hF : Measurable F)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) (ε : ℝ) (hε : 0 < ε) :
    let C := (Fintype.card S * (Fintype.card R + 1) : ℝ) *
      (2 * ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2 +
        (p : ℝ) * γmax^2 * b^(p-1)))
    (ν ⊗ₘ sourceHistoryInnovationKernel σ F hF γ).real
      {θxy | ε ≤ (∑ i, (θxy.2.1 i - θxy.2.2 i)^2) / (Fintype.card D : ℝ)} ≤
        C / ((Fintype.card D : ℝ) * ε) + ν.real (sourceQueryGramEvent F a b)ᶜ := by
  dsimp only
  unfold sourceHistoryInnovationKernel
  apply psd_history_coupling_tail ν _ _ _ _ (sourceQueryGramEvent F a b)
    (measurableSet_sourceQueryGramEvent F hF a b)
  · have hb : 0 ≤ b := le_trans ha.le hab
    positivity
  · exact_mod_cast Fintype.card_pos
  · exact hε
  · intro θ hθ
    exact finiteSourceInnovation_frobenius_bound hp σ (F θ) a b ha hab hθ.1 hθ.2
      γ γmin γmax hmin hγ

/-- Probability convergence from a dimension-vanishing comparison bound and
vanishing bad-event mass. Both limiting assumptions are explicit. -/
theorem localized_dimension_tail_tendsto
    (err bad dim : ℕ → ℝ) (C ε : ℝ) (hε : 0 < ε)
    (hnonneg : ∀ n, 0 ≤ err n)
    (hbound : ∀ n, err n ≤ C / (dim n * ε) + bad n)
    (hdim : Filter.Tendsto dim Filter.atTop Filter.atTop)
    (hbad : Filter.Tendsto bad Filter.atTop (nhds 0)) :
    Filter.Tendsto err Filter.atTop (nhds 0) := by
  have hd := Filter.Tendsto.atTop_mul_const hε hdim
  have hsmall : Filter.Tendsto (fun n => C / (dim n * ε)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hd
  exact squeeze_zero hnonneg hbound (by simpa only [zero_add] using hsmall.add hbad)

end SourceHistoryCoupling
end AmpLean
