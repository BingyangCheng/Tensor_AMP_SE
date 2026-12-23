import AmpLean.GaussianStoppedHistory

/-! The finite causal-conditioning construction applies to the normalized
ordered-tensor gradient when each query depends measurably on past responses
and external covariates. `SourceGramStack` derives the innovation condition
on the selected events from the query Gram bounds in Lemma D.3. -/

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace AmpLean

/-- One normalized source query, with output indexed by the ambient coordinate
and input indexed by the ordered tensor coordinates. -/
noncomputable def finiteSingleSourceQuery {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (f : I → ℝ) (γ : (Fin p → I) → ℝ) : Matrix I (Fin p → I) ℝ :=
  fun i w => finiteSourceResponseMatrix (fun j (_ : Unit) => f j) γ ((), i) w

/-- The source query matrix is polynomial, hence continuous, in the query vector. -/
theorem continuous_finiteSingleSourceQuery {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (γ : (Fin p → I) → ℝ) :
    Continuous (fun f : I → ℝ => finiteSingleSourceQuery f γ) := by
  unfold finiteSingleSourceQuery finiteSourceResponseMatrix sourceResponseMatrix
  change Continuous (fun f : I → ℝ => fun i w =>
    ((Real.sqrt (Fintype.card I : ℝ)) ^ (p - 1))⁻¹ *
      (γ w * ∑ k : Fin p, (if w k = i then 1 else 0) *
        ∏ a ∈ Finset.univ.erase k, f (w a)))
  fun_prop

/-- A measurable history-dependent source query gives a measurable observation matrix. -/
theorem measurable_finiteSingleSourceQuery {Θ I : Type*}
    [MeasurableSpace Θ] [Fintype I] [DecidableEq I] {p : ℕ}
    (f : Θ → I → ℝ) (hf : Measurable f) (γ : (Fin p → I) → ℝ) :
    Measurable (fun θ => finiteSingleSourceQuery (f θ) γ) :=
  (continuous_finiteSingleSourceQuery γ).measurable.comp hf

/-- The actual response is the coordinate derivative of the normalized
Hamiltonian, with the same Gaussian tensor coordinates used in every query. -/
theorem finiteSingleSourceQuery_coordinate_derivative {I : Type*}
    [Fintype I] [DecidableEq I] {p : ℕ}
    (f : I → ℝ) (γ G : (Fin p → I) → ℝ) (j : I) :
    HasDerivAt
      (fun t : ℝ => ((Real.sqrt (Fintype.card I : ℝ)) ^ (p - 1))⁻¹ *
        (∑ w : Fin p → I, γ w * G w *
          ∏ k : Fin p, (f (w k) + t * (if w k = j then 1 else 0))))
      ((finiteSingleSourceQuery f γ).mulVec G j) 0 := by
  exact finiteSourceResponse_coordinate_derivative (fun i (_ : Unit) => f i) γ G () j

/-- Source observation matrices for a causal sequence of query vectors. -/
noncomputable def sourceCausalQueries {Θ I : Type} [Fintype I] [DecidableEq I] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ) (γ : (Fin p → I) → ℝ) :
    (t : ℕ) → GaussianHistory Θ I t → Matrix I (Fin p → I) ℝ :=
  fun t θ => finiteSingleSourceQuery (f t θ) γ

theorem measurable_sourceCausalQueries {Θ I : Type}
    [MeasurableSpace Θ] [Fintype I] [DecidableEq I] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (hf : ∀ t, Measurable (f t)) (γ : (Fin p → I) → ℝ) (t : ℕ) :
    Measurable (sourceCausalQueries f γ t) :=
  measurable_finiteSingleSourceQuery (f t) (hf t) γ

/-- Finite-history conditional law for actual normalized source responses on
surviving paths. `source_history_innovation_d3` in `SourceGramStack` verifies the
innovation covariance hypothesis on the query Gram event. -/
theorem source_finite_history_local_conditioning {Ω : Type*} {Θ I : Type}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype I] [DecidableEq I] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)
    (hf : ∀ t, Measurable (f t)) (γ : (Fin p → I) → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → (Fin p → I) → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → I)) (hind : IndepFun e G μ)
    (E : (t : ℕ) → Set (GaussianHistory Θ I t))
    (hE : ∀ t, MeasurableSet (E t)) (T : ℕ)
    (hgood : ∀ t < T, ∀ θ ∈ E t,
      IsUnit ((sourceCausalQueries f γ t θ *
        (gaussianHistoryBelief (sourceCausalQueries f γ) (measurable_sourceCausalQueries f hf γ) t).factor θ) *
        (sourceCausalQueries f γ t θ *
        (gaussianHistoryBelief (sourceCausalQueries f γ) (measurable_sourceCausalQueries f hf γ) t).factor θ).transpose)) :
    ∀ᵐ θ ∂(gaussianSurvivingMeasure (sourceCausalQueries f γ) E μ e G T).map
        (gaussianObservedHistory (sourceCausalQueries f γ) e G T),
      condDistrib G (gaussianObservedHistory (sourceCausalQueries f γ) e G T)
        (gaussianSurvivingMeasure (sourceCausalQueries f γ) E μ e G T) θ =
          (gaussianHistoryBelief (sourceCausalQueries f γ)
            (measurable_sourceCausalQueries f hf γ) T).kernel θ :=
  gaussian_stopped_history_conditioning (sourceCausalQueries f γ)
    (measurable_sourceCausalQueries f hf γ) E μ e G he hG hnoise hind T hE hgood

end AmpLean
