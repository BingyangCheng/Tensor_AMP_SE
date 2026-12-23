import AmpLean.ProbabilityContinuity

/-! A deterministic probability limit retains an everywhere-valid closed
constraint. This will preserve PSD for realizable covariance limits. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem probabilityLimit_mem_closed {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (x : E) (hx : ProbabilityLimit μ X x)
    (C : Set E) (hC : IsClosed C) (hmem : ∀ n ω, X n ω ∈ C) : x ∈ C := by
  by_contra hn
  have h := probabilityLimit_bad_neighborhood μ X x hx Cᶜ (hC.isOpen_compl.mem_nhds hn)
  have he (n : ℕ) : {ω | X n ω ∉ Cᶜ} = Set.univ := by
    ext ω
    simp [hmem n ω]
  simp only [he, measureReal_univ_eq_one] at h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h10

theorem isClosed_real_posSemidef {R : Type*} [Fintype R] :
    IsClosed {A : Matrix R R ℝ | A.PosSemidef} := by
  have hstar : (star : ℝ → ℝ) = id := by funext x; exact star_trivial x
  have he : {A : Matrix R R ℝ | A.PosSemidef} =
      {A | A.transpose = A} ∩ ⋂ x : R → ℝ, {A | 0 ≤ dotProduct x (A.mulVec x)} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.PosSemidef,
      Matrix.IsHermitian, Matrix.conjTranspose, star_trivial, hstar, Matrix.map_id]
  rw [he]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_id)
  apply isClosed_iInter
  intro x
  exact isClosed_le continuous_const (by fun_prop)

end AmpLean
