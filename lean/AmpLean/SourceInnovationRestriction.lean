import AmpLean.SourceInnovationBlocks

/-! Exact Schur-complement action away from the enlarged query span. -/

namespace AmpLean
section InnovationRestriction
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem speciesInner_species_mul (σ : D → S) (s : S) (c : S → ℝ) (x z : D → ℝ) :
    speciesInner σ s x (fun i => c (σ i) * z i) = c s * speciesInner σ s x z := by
  simp only [speciesInner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hs : σ i = s
  · simp only [hs, ite_true]; ring
  · simp [hs]

theorem sourceNewCross_transpose_mulVec_orthogonal {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (c : S → R → ℝ) (z : D → ℝ)
    (hz : ∀ s, speciesInner σ s (q none) z = 0) :
    (sourceNewCross q (fun w => γ (σ ∘ w))).transpose.mulVec
      (fun ri => c (σ ri.2) ri.1 * z ri.2) =
      fun i => (∑ r, sourceNewKernel σ q γ (σ i) r * c (σ i) r) * z i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    sourceNewCross_apply, add_mul, Finset.sum_add_distrib]
  have hc (r : R) : (∑ j, q none j * q (some r) i * speciesCovarianceHessian γ
      (speciesQueryOverlap σ q (some r) none) (σ j) (σ i) * (c (σ j) r * z j)) = 0 := by
    have h := species_weighted_sum σ
      (fun s => q (some r) i * speciesCovarianceHessian γ
        (speciesQueryOverlap σ q (some r) none) s (σ i) * c s r) (q none) z
    simp only [hz, mul_zero, Finset.sum_const_zero] at h
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  simp only [hc, add_zero]
  simp [Finset.sum_mul, mul_assoc]

theorem sourceOldDiagonal_inverse_newCross {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hK : ∀ i, IsUnit (sourceHistoryKernel σ q γ (σ i))) (z : D → ℝ) :
    (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w)))⁻¹.mulVec
      (fun ri => sourceNewKernel σ q γ (σ ri.2) ri.1 * z ri.2) =
      fun ri => sourceNewRegression σ q γ (σ ri.2) ri.1 * z ri.2 := by
  rw [sourceOldDiagonal_speciesBlock, speciesBlock_inverse σ _ hK]
  funext ⟨r,i⟩
  rw [speciesBlock_mulVec]
  simp [sourceNewRegression, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem sourceInnovationCovariance_mulVec_orthogonal {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))))
    (hD : (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef)
    (z : D → ℝ) (hz : ∀ r s, speciesInner σ s (q r) z = 0) :
    (sourceInnovationCovariance q (fun w => γ (σ ∘ w))).mulVec z =
      fun i => sourceInnovationVariance σ q γ (σ i) * z i := by
  have hK : ∀ i, IsUnit (sourceHistoryKernel σ q γ (σ i)) := by
    rw [sourceOldDiagonal_speciesBlock] at hD
    exact fun i => (speciesBlock_coordinate_posDef σ _ hD i).isUnit
  have hC := sourceNewCross_mulVec_orthogonal σ q γ z (fun r => hz (some r))
  have hi := sourceResponseCovariance_inverse_agrees σ (fun r => q (some r)) γ hM hD.isUnit
    ((sourceNewCross q (fun w => γ (σ ∘ w))).mulVec z)
    (by
      intro r s t
      rw [hC]
      change speciesInner σ s (q (some t))
        (fun i => sourceNewKernel σ q γ (σ i) r * z i) = 0
      rw [speciesInner_species_mul σ s (fun s => sourceNewKernel σ q γ s r), hz, mul_zero])
  rw [sourceInnovationCovariance, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hi, hC, sourceOldDiagonal_inverse_newCross σ q γ hK z,
    sourceNewSelf_mulVec_orthogonal σ q γ z (hz none),
    sourceNewCross_transpose_mulVec_orthogonal σ q γ _ z (hz none)]
  funext i
  simp [sourceInnovationVariance, dotProduct, sub_mul]

end InnovationRestriction
end AmpLean
