import AmpLean.SourceNormalProbability

/-! The new-query Gaussian conditioning mean, after subtracting the prescribed
reaction. Its discrepancy from finite history regression is exactly the
cross-response action on the normal error plus the new reaction error. -/

namespace AmpLean
set_option maxHeartbeats 800000
section ConditionalMean
variable {D R S : Type*} [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourceHistoryRegression (σ : D → S) (β : S → R → ℝ)
    (w : R × D → ℝ) : D → ℝ := fun i => ∑ r, β (σ i) r * w (r,i)

noncomputable def sourceCorrectedMean {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (b : Option R → R → S → ℝ) : D → ℝ :=
  (sourceNewCross q (fun u => γ (σ ∘ u))).transpose.mulVec
    ((sourceResponseCovariance (fun r => q (some r)) (fun u => γ (σ ∘ u)))⁻¹.mulVec
      (w + fun li => sourceReactionVector σ q b (some li.1) li.2)) -
    sourceReactionVector σ q b none

theorem sourceCorrectedMean_gaussianRegression {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (b : Option R → R → S → ℝ) :
    (sourceNewResponse q (fun u => γ (σ ∘ u))).mulVec
      ((gaussianRegression (sourceResponseMatrix (fun r => q (some r))
        (fun u => γ (σ ∘ u)))).mulVec
          (w + fun li => sourceReactionVector σ q b (some li.1) li.2)) -
        sourceReactionVector σ q b none = sourceCorrectedMean σ q γ w b := by
  simp only [sourceCorrectedMean, gaussianRegression, sourceResponseCovariance,
    sourceNewCross, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem sourceNewCross_transpose_split {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : R × D → ℝ) (i : D) :
    (sourceNewCross q (fun u => γ (σ ∘ u))).transpose.mulVec z i =
      (∑ r, sourceNewKernel σ q γ (σ i) r * z (r,i)) +
        (sourceCrossPast q (fun u => γ (σ ∘ u))).mulVec z (none,i) := by
  have he (r : R) (j : D) :
      (sourceNewCross q (fun u => γ (σ ∘ u))).transpose i (r,j) =
        sourceResponseCovariance q (fun u => γ (σ ∘ u)) (none,i) (some r,j) := by
    simp only [sourceNewCross, Matrix.transpose_mul, Matrix.transpose_transpose]
    rfl
  have hq (r : R) : speciesQueryOverlap σ q none (some r) =
      speciesQueryOverlap σ q (some r) none := by
    funext s
    simp only [speciesQueryOverlap, speciesInner, mul_comm]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, he,
    sourceResponseCovariance_split, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  simp only [sourceDiagonalCovariance_species_apply, hq, sourceNewKernel]
  simp

theorem sourceNewCross_preconditioned {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s)) :
    (sourceNewCross q (fun u => γ (σ ∘ u))).transpose.mulVec
      ((sourceDiagonalCovariance (fun r => q (some r)) (fun u => γ (σ ∘ u)))⁻¹.mulVec w) =
      sourceHistoryRegression σ (sourceNewRegression σ q γ) w +
        sourceReactionVector σ q
          (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) none := by
  funext i
  rw [sourceNewCross_transpose_split, sourceCrossPast_preconditioned σ q γ w hK]
  congr 1
  rw [sourceOldDiagonal_speciesBlock, speciesBlock_inverse σ _ (fun i => hK (σ i))]
  simp_rw [speciesBlock_mulVec]
  have hs : ((sourceHistoryKernel σ q γ (σ i))⁻¹).transpose =
      (sourceHistoryKernel σ q γ (σ i))⁻¹ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (sourceSpeciesKernel_posSemidef σ (fun r => q (some r)) γ i).inv.1
  change dotProduct (sourceNewKernel σ q γ (σ i))
      ((sourceHistoryKernel σ q γ (σ i))⁻¹.mulVec (fun r => w (r,i))) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]
  rfl

theorem sourceCorrectedMean_error_identity {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (b : Option R → R → S → ℝ) (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s)) :
    sourceCorrectedMean σ q γ w b - sourceHistoryRegression σ (sourceNewRegression σ q γ) w =
      (sourceNewCross q (fun u => γ (σ ∘ u))).transpose.mulVec
        (sourceNormalError σ q γ w b) +
      (sourceReactionVector σ q
        (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) none -
        sourceReactionVector σ q b none) := by
  unfold sourceCorrectedMean sourceNormalError
  rw [Matrix.mulVec_sub, sourceNewCross_preconditioned σ q γ w hK]
  abel

end ConditionalMean
end AmpLean
