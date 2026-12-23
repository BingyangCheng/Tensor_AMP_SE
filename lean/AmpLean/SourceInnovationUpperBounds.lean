import AmpLean.SourceInnovationPSD

/-! Conditional-covariance upper bounds inherited from the enlarged response
and same-slot Grams. No innovation lower spectral bound is used. -/

namespace AmpLean
section InnovationUpperBounds
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem sourceNewSelf_upper {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (C : ℝ)
    (hU : (C • (1 : Matrix (Option R × D) (Option R × D) ℝ) -
      sourceResponseCovariance q γ).PosSemidef) :
    (C • (1 : Matrix D D ℝ) - sourceNewSelf q γ).PosSemidef := by
  have h := hU.submatrix (fun i => (none,i))
  have he : (C • (1 : Matrix (Option R × D) (Option R × D) ℝ) -
      sourceResponseCovariance q γ).submatrix (fun i => (none,i)) (fun i => (none,i)) =
      C • (1 : Matrix D D ℝ) - sourceNewSelf q γ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    · simp [Matrix.one_apply]
  rw [he] at h
  exact h

theorem sourceInnovationCovariance_upper {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (C : ℝ)
    (hU : (C • (1 : Matrix (Option R × D) (Option R × D) ℝ) -
      sourceResponseCovariance q γ).PosSemidef) :
    (C • (1 : Matrix D D ℝ) - sourceInnovationCovariance q γ).PosSemidef := by
  have hM : (sourceResponseCovariance (fun r => q (some r)) γ).PosSemidef := by
    simpa only [sourceResponseCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (sourceResponseMatrix (fun r => q (some r)) γ)
  have hc := hM.inv.conjTranspose_mul_mul_same (sourceNewCross q γ)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hc
  have he : C • (1 : Matrix D D ℝ) - sourceInnovationCovariance q γ =
      (C • 1 - sourceNewSelf q γ) +
        (sourceNewCross q γ).transpose * (sourceResponseCovariance (fun r => q (some r)) γ)⁻¹ *
          sourceNewCross q γ := by unfold sourceInnovationCovariance; abel
  rw [he]
  exact (sourceNewSelf_upper q γ C hU).add hc

theorem sourceInnovationDiagonal_upper {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (C : ℝ)
    (hU : (C • (1 : Matrix (Option R × D) (Option R × D) ℝ) -
      sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).PosSemidef) :
    (C • (1 : Matrix D D ℝ) - Matrix.diagonal
      (fun i => sourceInnovationVariance σ q γ (σ i))).PosSemidef := by
  have hv (i : D) : 0 ≤ C - sourceInnovationVariance σ q γ (σ i) := by
    have hd := hU.2 (Pi.single (none,i) 1)
    simp only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, mul_one,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      sourceDiagonalCovariance_species_apply, ite_true, one_mul] at hd
    have hk := (sourceSpeciesKernel_posSemidef σ (fun r : R => q (some r)) γ i).inv.2
      (sourceNewKernel σ q γ (σ i))
    change 0 ≤ dotProduct (sourceNewKernel σ q γ (σ i)) (sourceNewRegression σ q γ (σ i)) at hk
    dsimp only [sourceInnovationVariance]
    linarith
  have he : C • (1 : Matrix D D ℝ) - Matrix.diagonal
      (fun i => sourceInnovationVariance σ q γ (σ i)) =
      Matrix.diagonal (fun i => C - sourceInnovationVariance σ q γ (σ i)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
  rw [he]
  exact Matrix.posSemidef_diagonal_iff.mpr hv

end InnovationUpperBounds
end AmpLean
