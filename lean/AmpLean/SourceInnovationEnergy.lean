import AmpLean.SourceInnovationRank
import AmpLean.SymmetricRankEnergy

/-! Quantitative common-Gaussian coupling once finite covariance upper bounds
are supplied. The bounds are explicit inputs here, not inferred from rank. -/

open MeasureTheory
namespace AmpLean

theorem psd_sqrt_vector_energy {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (hA : A.PosSemidef) (z : D → ℝ) :
    dotProduct (hA.sqrt.mulVec z) (hA.sqrt.mulVec z) = dotProduct z (A.mulVec z) := by
  have ht : hA.sqrt.transpose = hA.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef_sqrt.1
  calc
    _ = dotProduct z ((hA.sqrt.transpose * hA.sqrt).mulVec z) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = _ := by rw [ht, hA.sqrt_mul_self]

theorem psd_sqrt_difference_energy_bound {D : Type*} [Fintype D] [DecidableEq D]
    (A B : Matrix D D ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) (C₁ C₂ : ℝ)
    (h₁ : (C₁ • (1 : Matrix D D ℝ) - A).PosSemidef)
    (h₂ : (C₂ • (1 : Matrix D D ℝ) - B).PosSemidef) (z : D → ℝ) :
    dotProduct ((hA.sqrt - hB.sqrt).mulVec z) ((hA.sqrt - hB.sqrt).mulVec z) ≤
      (2 * (C₁ + C₂)) * dotProduct z z := by
  have hu (M : Matrix D D ℝ) (C : ℝ) (h : (C • (1 : Matrix D D ℝ) - M).PosSemidef) :
      dotProduct z (M.mulVec z) ≤ C * dotProduct z z := by
    have hx := h.2 z
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hx
    linarith
  have he : dotProduct ((hA.sqrt - hB.sqrt).mulVec z) ((hA.sqrt - hB.sqrt).mulVec z) ≤
      2 * (dotProduct (hA.sqrt.mulVec z) (hA.sqrt.mulVec z) +
        dotProduct (hB.sqrt.mulVec z) (hB.sqrt.mulVec z)) := by
    simp only [Matrix.sub_mulVec, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [sq_nonneg (hA.sqrt.mulVec z i + hB.sqrt.mulVec z i)]
  rw [psd_sqrt_vector_energy, psd_sqrt_vector_energy] at he
  nlinarith [hu A C₁ h₁, hu B C₂ h₂]

section InnovationEnergy
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem sourceInnovationSqrt_frobenius_bound {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))))
    (hD : (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef)
    (C₁ C₂ : ℝ) (hC : 0 ≤ C₁ + C₂)
    (h₁ : (C₁ • (1 : Matrix D D ℝ) - sourceInnovationCovariance q (fun w => γ (σ ∘ w))).PosSemidef)
    (h₂ : (C₂ • (1 : Matrix D D ℝ) - Matrix.diagonal
      (fun i => sourceInnovationVariance σ q γ (σ i))).PosSemidef) :
    let hSigma := sourceInnovationCovariance_posSemidef q (fun w => γ (σ ∘ w)) hM
    let hV := sourceInnovationDiagonal_posSemidef σ q γ hD
    (∑ i, ∑ j, (hSigma.sqrt i j - hV.sqrt i j)^2) ≤
      (Fintype.card S * (Fintype.card R + 1) : ℝ) * (2 * (C₁ + C₂)) := by
  dsimp only
  let hSigma := sourceInnovationCovariance_posSemidef q (fun w => γ (σ ∘ w)) hM
  let hV := sourceInnovationDiagonal_posSemidef σ q γ hD
  have he := symmetric_frobenius_le_rank (hSigma.sqrt - hV.sqrt)
    (hSigma.posSemidef_sqrt.1.sub hV.posSemidef_sqrt.1) (2 * (C₁ + C₂))
    (psd_sqrt_difference_energy_bound _ _ hSigma hV C₁ C₂ h₁ h₂)
  have hr : (((hSigma.sqrt - hV.sqrt).rank : ℕ) : ℝ) ≤
      (Fintype.card S * (Fintype.card R + 1) : ℝ) := by
    exact_mod_cast sourceInnovationSqrt_rank σ q γ hM hD
  exact he.trans (mul_le_mul_of_nonneg_right hr (mul_nonneg (by norm_num) hC))

end InnovationEnergy
end AmpLean
