import AmpLean.GaussianHistoryStack
import AmpLean.GaussianSourceHistory

/-! Connection of the actual source query-column Gram bounds to the stacked
response Gram and the innovation condition in causal Gaussian conditioning. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

/-- Positive definiteness is unchanged by a bijective row/column relabeling. -/
theorem matrix_posDef_reindex {R S : Type*} [Fintype R] [Fintype S]
    (M : Matrix R R ℝ) (e : S ≃ R) (hM : M.PosDef) : (M.submatrix e e).PosDef := by
  refine ⟨hM.isHermitian.submatrix e, ?_⟩
  intro x hx
  have hn : x ∘ e.symm ≠ 0 := by
    intro he
    apply hx
    ext i
    simpa only [Function.comp_def, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun he (e i)
  have hp := hM.2 (x ∘ e.symm) hn
  rw [Matrix.submatrix_mulVec_equiv]
  simpa only [star_trivial, comp_equiv_symm_dotProduct] using hp

/-- Relabel the source's (query, coordinate) rows into the chronological
response stack. The map is a genuine finite equivalence, including time zero. -/
def sourceStackRowEquiv (I : Type) :
    (t : ℕ) → (GaussianStackIndex Unit t × I) ≃ GaussianStackIndex I t
  | 0 => Equiv.equivEmpty (Empty × I)
  | t + 1 => (Equiv.sumProdDistrib (GaussianStackIndex Unit t) Unit I).trans
      (Equiv.sumCongr (sourceStackRowEquiv I t) (Equiv.uniqueProd I Unit))

section SourceStack
variable {Θ I : Type} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
variable (f : (t : ℕ) → GaussianHistory Θ I t → I → ℝ)

/-- Query columns selected along the observed history. -/
def sourceHistoryQueries : (t : ℕ) → GaussianHistory Θ I t → Matrix I (GaussianStackIndex Unit t) ℝ
  | 0 => fun _ => 0
  | t + 1 => fun θz => Matrix.fromCols (sourceHistoryQueries t θz.1) (fun i (_ : Unit) => f t θz.1 i)

/-- The enlarged query matrix is known before the next response is observed. -/
def sourceEnlargedQueries (t : ℕ) (θ : GaussianHistory Θ I t) :
    Matrix I (GaussianStackIndex Unit t ⊕ Unit) ℝ :=
  Matrix.fromCols (sourceHistoryQueries f t θ) (fun i (_ : Unit) => f t θ i)

omit [MeasurableSpace Θ] in
/-- The chronological observation matrix is exactly the D.3 gradient matrix
after a row relabeling. No covariance equality is assumed. -/
theorem source_history_stack_matrix {p : ℕ} (γ : (Fin p → I) → ℝ)
    (t : ℕ) (θ : GaussianHistory Θ I t) :
    (gaussianHistoryStack (sourceCausalQueries f γ) t θ).submatrix (sourceStackRowEquiv I t) id =
      finiteSourceResponseMatrix (sourceHistoryQueries f t θ) γ := by
  induction t with
  | zero =>
      ext ⟨r, i⟩ w
      exact r.elim
  | succ t ih =>
      ext ⟨r, i⟩ w
      cases r with
      | inl r =>
          have he := congrFun (congrFun (ih θ.1) (r, i)) w
          simpa only [Matrix.submatrix_apply, sourceStackRowEquiv, Equiv.trans_apply,
            Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl,
            gaussianHistoryStack, Matrix.fromRows_apply_inl,
            sourceHistoryQueries, finiteSourceResponseMatrix, sourceResponseMatrix,
            Matrix.smul_apply, smul_eq_mul, Matrix.fromCols_apply_inl, id_eq] using he
      | inr r =>
          rfl

omit [MeasurableSpace Θ] in
/-- D.3's original query-Gram and amplitude assumptions imply positivity of
the actual chronological response Gram. -/
theorem source_history_stack_posDef [Nonempty I] {p : ℕ} (hp : 3 ≤ p)
    (γ : (Fin p → I) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax)
    (t : ℕ) (θ : GaussianHistory Θ I t) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card I : ℝ)⁻¹ •
      ((sourceHistoryQueries f t θ).transpose * sourceHistoryQueries f t θ) - a • 1).PosSemidef)
    (hFU : (b • 1 - (Fintype.card I : ℝ)⁻¹ •
      ((sourceHistoryQueries f t θ).transpose * sourceHistoryQueries f t θ)).PosSemidef) :
    (gaussianHistoryStack (sourceCausalQueries f γ) t θ *
      (gaussianHistoryStack (sourceCausalQueries f γ) t θ).transpose).PosDef := by
  let A := gaussianHistoryStack (sourceCausalQueries f γ) t θ
  let e := sourceStackRowEquiv I t
  have he : (A * A.transpose).submatrix e e =
      finiteSourceResponseCovariance (sourceHistoryQueries f t θ) γ := by
    rw [finiteSourceResponseCovariance, ← source_history_stack_matrix f γ t θ,
      Matrix.transpose_submatrix]
    exact (Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id)
  have hpM := finiteSourceResponseCovariance_posDef hp (sourceHistoryQueries f t θ)
    a b ha hab hFL hFU γ γmin γmax hmin hγ
  rw [← he] at hpM
  have hpA := matrix_posDef_reindex _ e.symm hpM
  simpa only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply,
    Matrix.submatrix_id_id] using hpA

/-- The actual adaptive innovation is positive definite under D.3 bounds on
the enlarged query columns; innovation invertibility is now a conclusion. -/
theorem source_history_innovation_d3 [Nonempty I] {p : ℕ} (hp : 3 ≤ p)
    (hf : ∀ t, Measurable (f t))
    (γ : (Fin p → I) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax)
    (t : ℕ) (θ : GaussianHistory Θ I t) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card I : ℝ)⁻¹ •
      ((sourceEnlargedQueries f t θ).transpose * sourceEnlargedQueries f t θ) - a • 1).PosSemidef)
    (hFU : (b • 1 - (Fintype.card I : ℝ)⁻¹ •
      ((sourceEnlargedQueries f t θ).transpose * sourceEnlargedQueries f t θ)).PosSemidef) :
    ((sourceCausalQueries f γ t θ *
      (gaussianHistoryBelief (sourceCausalQueries f γ) (measurable_sourceCausalQueries f hf γ) t).factor θ) *
      (sourceCausalQueries f γ t θ *
      (gaussianHistoryBelief (sourceCausalQueries f γ) (measurable_sourceCausalQueries f hf γ) t).factor θ).transpose).PosDef := by
  have hpM := source_history_stack_posDef f hp γ γmin γmax hmin hγ
    (t + 1) (θ, 0) a b ha hab hFL hFU
  exact gaussian_history_innovation_posDef (sourceCausalQueries f γ)
    (measurable_sourceCausalQueries f hf γ) t θ hpM

/-- Finite source conditioning localized by the original query-Gram bounds.
The probability of these events and source row-law convergence are not assumed
or proved by this finite-system result. -/
theorem source_history_conditioning_d3 {Ω : Type*} [MeasurableSpace Ω] [Nonempty I]
    {p : ℕ} (hp : 3 ≤ p) (hf : ∀ t, Measurable (f t))
    (γ : (Fin p → I) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → (Fin p → I) → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → I)) (hind : IndepFun e G μ)
    (E : (t : ℕ) → Set (GaussianHistory Θ I t)) (hE : ∀ t, MeasurableSet (E t))
    (T : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ∀ t < T, ∀ θ ∈ E t, ((Fintype.card I : ℝ)⁻¹ •
      ((sourceEnlargedQueries f t θ).transpose * sourceEnlargedQueries f t θ) - a • 1).PosSemidef)
    (hFU : ∀ t < T, ∀ θ ∈ E t, (b • 1 - (Fintype.card I : ℝ)⁻¹ •
      ((sourceEnlargedQueries f t θ).transpose * sourceEnlargedQueries f t θ)).PosSemidef) :
    ∀ᵐ θ ∂(gaussianSurvivingMeasure (sourceCausalQueries f γ) E μ e G T).map
        (gaussianObservedHistory (sourceCausalQueries f γ) e G T),
      condDistrib G (gaussianObservedHistory (sourceCausalQueries f γ) e G T)
        (gaussianSurvivingMeasure (sourceCausalQueries f γ) E μ e G T) θ =
          (gaussianHistoryBelief (sourceCausalQueries f γ)
            (measurable_sourceCausalQueries f hf γ) T).kernel θ := by
  apply source_finite_history_local_conditioning f hf γ μ e G he hG hnoise hind E hE T
  intro t ht θ hθ
  exact (source_history_innovation_d3 f hp hf γ γmin γmax hmin hγ
    t θ a b ha hab (hFL t ht θ hθ) (hFU t ht θ hθ)).isUnit

end SourceStack

end AmpLean
