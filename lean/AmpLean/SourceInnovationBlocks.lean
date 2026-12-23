import AmpLean.SpeciesBlockMatrices
import AmpLean.GaussianProjection

/-! The old/new blocks of the actual source response Gram. `none` indexes the
new query and `some r` indexes the past. All identities are finite-system ones. -/

namespace AmpLean
section InnovationBlocks
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem species_weighted_sum (σ : D → S) (w : S → ℝ) (x z : D → ℝ) :
    (∑ i, w (σ i) * x i * z i) = ∑ s, w s * speciesInner σ s x z := by
  simp only [speciesInner, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_assoc]

noncomputable def sourceHistoryKernel {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (s : S) : Matrix R R ℝ :=
  fun r t => speciesCovarianceGradient γ (speciesQueryOverlap σ q (some r) (some t)) s

noncomputable def sourceNewKernel {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (s : S) : R → ℝ :=
  fun r => speciesCovarianceGradient γ (speciesQueryOverlap σ q (some r) none) s

noncomputable def sourceNewResponse {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix D (Fin p → D) ℝ :=
  (sourceResponseMatrix q γ).submatrix (fun i => (none,i)) id

noncomputable def sourceNewCross {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) D ℝ :=
  sourceResponseMatrix (fun r => q (some r)) γ * (sourceNewResponse q γ).transpose

noncomputable def sourceNewSelf {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix D D ℝ :=
  sourceNewResponse q γ * (sourceNewResponse q γ).transpose

noncomputable def sourceInnovationCovariance {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix D D ℝ :=
  sourceNewSelf q γ - (sourceNewCross q γ).transpose *
    (sourceResponseCovariance (fun r => q (some r)) γ)⁻¹ * sourceNewCross q γ

noncomputable def sourceNewRegression {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (s : S) : R → ℝ :=
  (sourceHistoryKernel σ q γ s)⁻¹.mulVec (sourceNewKernel σ q γ s)

noncomputable def sourceInnovationVariance {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (s : S) : ℝ :=
  speciesCovarianceGradient γ (speciesQueryOverlap σ q none none) s -
    dotProduct (sourceNewKernel σ q γ s) (sourceNewRegression σ q γ s)

theorem sourceOldDiagonal_speciesBlock {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w)) =
      speciesBlock σ (sourceHistoryKernel σ q γ) := by
  ext ⟨r,i⟩ ⟨t,j⟩
  rw [sourceDiagonalCovariance_species_apply]
  simp [speciesBlock, sourceHistoryKernel, speciesQueryOverlap]
  rfl

theorem sourceNewCross_apply {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (r : R) (i j : D) :
    sourceNewCross q (fun w => γ (σ ∘ w)) (r,i) j =
      (if i = j then 1 else 0) * sourceNewKernel σ q γ (σ i) r +
      q none i * q (some r) j * speciesCovarianceHessian γ
        (speciesQueryOverlap σ q (some r) none) (σ i) (σ j) := by
  exact sourceResponseCovariance_species_apply σ q γ (some r) none i j

theorem sourceNewSelf_apply {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (i j : D) :
    sourceNewSelf q (fun w => γ (σ ∘ w)) i j =
      (if i = j then 1 else 0) *
        speciesCovarianceGradient γ (speciesQueryOverlap σ q none none) (σ i) +
      q none i * q none j * speciesCovarianceHessian γ
        (speciesQueryOverlap σ q none none) (σ i) (σ j) := by
  exact sourceResponseCovariance_species_apply σ q γ none none i j

theorem sourceNewCross_mulVec_orthogonal {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : D → ℝ)
    (hz : ∀ r s, speciesInner σ s (q (some r)) z = 0) :
    (sourceNewCross q (fun w => γ (σ ∘ w))).mulVec z =
      fun ri => sourceNewKernel σ q γ (σ ri.2) ri.1 * z ri.2 := by
  funext ⟨r,i⟩
  simp only [Matrix.mulVec, dotProduct, sourceNewCross_apply, add_mul, Finset.sum_add_distrib]
  have hc : (∑ j, q none i * q (some r) j * speciesCovarianceHessian γ
      (speciesQueryOverlap σ q (some r) none) (σ i) (σ j) * z j) = 0 := by
    have h := species_weighted_sum σ
      (fun s => q none i * speciesCovarianceHessian γ
        (speciesQueryOverlap σ q (some r) none) (σ i) s) (q (some r)) z
    simp only [hz, mul_zero, Finset.sum_const_zero] at h
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  rw [hc, add_zero]
  simp

theorem sourceNewSelf_mulVec_orthogonal {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : D → ℝ)
    (hz : ∀ s, speciesInner σ s (q none) z = 0) :
    (sourceNewSelf q (fun w => γ (σ ∘ w))).mulVec z = fun i =>
      speciesCovarianceGradient γ (speciesQueryOverlap σ q none none) (σ i) * z i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, sourceNewSelf_apply, add_mul, Finset.sum_add_distrib]
  have hc : (∑ j, q none i * q none j * speciesCovarianceHessian γ
      (speciesQueryOverlap σ q none none) (σ i) (σ j) * z j) = 0 := by
    have h := species_weighted_sum σ
      (fun s => q none i * speciesCovarianceHessian γ
        (speciesQueryOverlap σ q none none) (σ i) s) (q none) z
    simp only [hz, mul_zero, Finset.sum_const_zero] at h
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  rw [hc, add_zero]
  simp

theorem sourceInnovationCovariance_posSemidef {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) γ)) :
    (sourceInnovationCovariance q γ).PosSemidef := by
  rw [sourceInnovationCovariance]
  have h := gaussian_innovation_schur (sourceResponseMatrix (fun r => q (some r)) γ)
    (sourceNewResponse q γ) hM
  have ht : (sourceNewCross q γ).transpose = sourceNewResponse q γ *
      (sourceResponseMatrix (fun r => q (some r)) γ).transpose := by
    simp [sourceNewCross, Matrix.transpose_mul]
  rw [ht]
  simp only [sourceNewSelf, sourceResponseCovariance, sourceNewCross]
  rw [← h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose
      (sourceNewResponse q γ * gaussianResidual (sourceResponseMatrix (fun r => q (some r)) γ))

end InnovationBlocks
end AmpLean
