import AmpLean.SourceInnovationRestriction

/-! Nonnegativity of the species Schur variance, derived from the actual
same-slot covariance. The comparison covariance may be singular. -/

namespace AmpLean
section InnovationPSD
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem sourceSpeciesKernel_posSemidef {H : Type*} [Fintype H] {p : ℕ}
    (σ : D → S) (q : H → D → ℝ) (γ : (Fin p → S) → ℝ) (i : D) :
    Matrix.PosSemidef (fun r t : H =>
      speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) (σ i)) := by
  have h := (sourceDiagonalCovariance_posSemidef q (fun w => γ (σ ∘ w))).submatrix
    (fun r => (r,i))
  have he : (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).submatrix
      (fun r => (r,i)) (fun r => (r,i)) =
      fun r t => speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) (σ i) := by
    ext r t
    simp only [Matrix.submatrix_apply, sourceDiagonalCovariance_species_apply, ite_true, one_mul]
  rw [he] at h
  exact h

theorem sourceInnovationVariance_nonneg {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (i : D)
    (hK : IsUnit (sourceHistoryKernel σ q γ (σ i))) :
    0 ≤ sourceInnovationVariance σ q γ (σ i) := by
  let G : Matrix (Option R) (Option R) ℝ :=
    fun r t => speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) (σ i)
  have hG : G.PosSemidef := sourceSpeciesKernel_posSemidef σ q γ i
  let beta := sourceNewRegression σ q γ (σ i)
  let w : Option R → ℝ := fun r => r.elim 1 (fun a => -beta a)
  have he : (sourceHistoryKernel σ q γ (σ i)).mulVec beta = sourceNewKernel σ q γ (σ i) := by
    dsimp [beta, sourceNewRegression]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK),
      Matrix.one_mulVec]
  have hold (r : R) : G.mulVec w (some r) = 0 := by
    have h := congrFun he r
    change (∑ t, G (some r) (some t) * beta t) = G (some r) none at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, w, Option.elim,
      mul_one, mul_neg, Finset.sum_neg_distrib]
    rw [h]
    ring
  have hnew : G.mulVec w none = sourceInnovationVariance σ q γ (σ i) := by
    have hs (r : R) : G none (some r) = G (some r) none := by
      simpa only [star_trivial] using (hG.1.apply (some r) none)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, w, Option.elim,
      mul_one, mul_neg, Finset.sum_neg_distrib, hs]
    change G none none - ∑ r, G (some r) none * beta r = _
    rfl
  have h := hG.2 w
  change 0 ≤ dotProduct w (G.mulVec w) at h
  simp only [dotProduct, Fintype.sum_option, hnew, hold,
    mul_zero, Finset.sum_const_zero, add_zero] at h
  simpa [w] using h

theorem sourceInnovationDiagonal_posSemidef {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hD : (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef) :
    (Matrix.diagonal (fun i => sourceInnovationVariance σ q γ (σ i))).PosSemidef := by
  rw [sourceOldDiagonal_speciesBlock] at hD
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i =>
    sourceInnovationVariance_nonneg σ q γ i (speciesBlock_coordinate_posDef σ _ hD i).isUnit)

end InnovationPSD
end AmpLean
