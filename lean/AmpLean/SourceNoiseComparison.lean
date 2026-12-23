import AmpLean.SourcePopulationNoise
import AmpLean.SourceMeanProbability

/-! Both source innovation replacements on the same history/Gaussian product
space: the actual Schur square root, finite species scales, then population
scales. The good query-Gram probability and overlap limit remain explicit. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000
section NoiseComparison
variable {D R S : Type*} [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourceRootNoise {p : ℕ} (σ : D → S) (q : Option R → D → ℝ)
    (γ : (Fin p → S) → ℝ) (g : D → ℝ) : D → ℝ :=
  (totalPSDSqrt (sourceInnovationCovariance q (fun u => γ (σ ∘ u)))).mulVec g

noncomputable def sourceSpeciesNoise {p : ℕ} (σ : D → S) (q : Option R → D → ℝ)
    (γ : (Fin p → S) → ℝ) (g : D → ℝ) : D → ℝ :=
  fun i => Real.sqrt (sourceInnovationVariance σ q γ (σ i)) * g i

noncomputable def sourcePopulationNoise {p : ℕ} (σ : D → S) (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (g : D → ℝ) : D → ℝ :=
  fun i => Real.sqrt (sourceMomentVariance γ Q (σ i)) * g i

theorem source_root_species_noise_tail {Θ : Type*} [MeasurableSpace Θ] [Nonempty D]
    {p : ℕ} (hp : 3 ≤ p) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (σ : D → S) (F : Θ → Matrix D (Option R) ℝ) (hF : Measurable F)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax) (ε : ℝ) (hε : 0 < ε) :
    let C := (Fintype.card S * (Fintype.card R + 1) : ℝ) *
      (2 * ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2 +
        (p : ℝ) * γmax^2 * b^(p-1)))
    (ν.prod (standardGaussianVector D)).real {z |
      ε ≤ (∑ i, (sourceRootNoise σ (fun r i => normalizedQueryMatrix (F z.1) i r) γ z.2 i -
        sourceSpeciesNoise σ (fun r i => normalizedQueryMatrix (F z.1) i r) γ z.2 i)^2) /
          (Fintype.card D : ℝ)} ≤
      C / ((Fintype.card D : ℝ) * ε) + ν.real (sourceQueryGramEvent F a b)ᶜ := by
  dsimp only
  let q := fun θ r i => normalizedQueryMatrix (F θ) i r
  have hq : Measurable q := measurable_normalizedHistoryQueries F hF
  have hA := measurable_sourceInnovationCovariance q hq (fun u => γ (σ ∘ u))
  have hv := measurable_sourceInnovationVariance σ q hq γ
  have hr : Measurable (fun z : Θ × (D → ℝ) => sourceRootNoise σ (q z.1) γ z.2) :=
    measurable_varying_matrix_mulVec _ _
      (measurable_totalPSDSqrt.comp (hA.comp measurable_fst)) measurable_snd
  have hs : Measurable (fun z : Θ × (D → ℝ) => sourceSpeciesNoise σ (q z.1) γ z.2) := by
    apply measurable_pi_lambda
    intro i
    exact (Real.continuous_sqrt.measurable.comp
      (((measurable_pi_apply (σ i)).comp hv).comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd)
  have he : Measurable (fun z : Θ × (D → ℝ) =>
      (∑ i, (sourceRootNoise σ (q z.1) γ z.2 i - sourceSpeciesNoise σ (q z.1) γ z.2 i)^2) /
        (Fintype.card D : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun i _ =>
      (((measurable_pi_apply i).comp hr).sub ((measurable_pi_apply i).comp hs)).pow_const 2)
  have hd : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  apply history_product_event_bound_real ν (standardGaussianVector D)
    (sourceQueryGramEvent F a b) (measurableSet_sourceQueryGramEvent F hF a b) _
    (measurableSet_le measurable_const he) _ _ _
  · have hb : 0 ≤ b := ha.le.trans hab
    positivity
  · intro θ hθ
    obtain ⟨hPA,hPB,hbound⟩ := finiteSourceInnovation_frobenius_bound hp σ (F θ) a b ha hab
      hθ.1 hθ.2 γ γmin γmax hmin hγ
    have hroot : hPB.sqrt = Matrix.diagonal (fun i => Real.sqrt
        (sourceInnovationVariance σ (q θ) γ (σ i))) := by
      rw [← totalPSDSqrt_of_posSemidef _ hPB,
        totalPSDSqrt_diagonal _ (Matrix.posSemidef_diagonal_iff.mp hPB)]
    have ht := (psdGaussian_coupling_normalized_tail _ _ hPA hPB
      (Fintype.card D : ℝ) ε hd hε).trans
        (div_le_div_of_nonneg_right hbound (mul_nonneg hd.le hε.le))
    simpa only [sourceRootNoise, sourceSpeciesNoise, q, Set.mem_setOf_eq,
      totalPSDSqrt_of_posSemidef _ hPA, hroot, Matrix.mulVec_diagonal] using ht

end NoiseComparison

theorem source_root_species_noise_probability_limit {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (hF : ∀ n, Measurable (F n)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n))) (fun n z =>
      (∑ i, (sourceRootNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i -
        sourceSpeciesNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i)^2) /
          (Fintype.card (D n) : ℝ)) 0 := by
  intro ε hε
  have hn (n : ℕ) (z : Θ n × (D n → ℝ)) : 0 ≤
      (∑ i, (sourceRootNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i -
        sourceSpeciesNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i)^2) /
          (Fintype.card (D n) : ℝ) := by positivity
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (hn _ _)]
  apply localized_dimension_tail_tendsto _ _ _
    ((Fintype.card S * (Fintype.card R + 1) : ℝ) *
      (2 * ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2 +
        (p : ℝ) * γmax^2 * b^(p-1)))) ε hε
    (fun _ => measureReal_nonneg) _ hdim hbad
  intro n
  exact source_root_species_noise_tail hp (ν n) (σ n) (F n) (hF n)
    a b ha hab γ γmin γmax hmin hγ ε hε

theorem source_root_population_noise_probability_limit {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (hF : ∀ n, Measurable (F n)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r)) Q)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n))) (fun n z =>
      (∑ i, (sourceRootNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i -
        sourcePopulationNoise (σ n) γ Q z.2 i)^2) / (Fintype.card (D n) : ℝ)) 0 := by
  have h₁ := source_root_species_noise_probability_limit hp ν σ F hF a b ha hab
    γ γmin γmax hmin hγ hdim hbad
  have h₂ := finite_source_population_noise_probability_limit ν σ F hF γ Q hQ hK
  apply probabilityLimit_zero_of_nonneg_le (fun n => (ν n).prod (standardGaussianVector (D n))) _
    (fun n z => 2 * (((∑ i,
      (sourceRootNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i -
        sourceSpeciesNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i)^2) /
      (Fintype.card (D n) : ℝ)) +
      (∑ i, (sourceSpeciesNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2 i -
        sourcePopulationNoise (σ n) γ Q z.2 i)^2) / (Fintype.card (D n) : ℝ)))
  · intro n z
    positivity
  · intro n z
    have h := div_le_div_of_nonneg_right (vector_sq_error_triangle
      (sourceRootNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2)
      (sourceSpeciesNoise (σ n) (fun r i => normalizedQueryMatrix (F n z.1) i r) γ z.2)
      (sourcePopulationNoise (σ n) γ Q z.2)) (Nat.cast_nonneg (Fintype.card (D n)))
    simpa only [mul_div_assoc, add_div] using h
  · apply probabilityLimit_zero_const_mul _ _ (probabilityLimit_zero_add _ _ _ h₁ _) 2
    simpa only [sourceSpeciesNoise, sourcePopulationNoise, ← sub_mul] using h₂

end AmpLean
