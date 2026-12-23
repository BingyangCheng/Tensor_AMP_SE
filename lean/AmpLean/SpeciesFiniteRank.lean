import AmpLean.SpeciesCovariance

/-! A dimension-independent rank bound and annihilation of the old-query
orthogonal complement for the actual species-dependent cross-covariance. -/

namespace AmpLean
section SpeciesFiniteRank
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

/-- Columns are a history-column indicator times a species-restricted query.
There are |S| |R|² columns, independently of the ambient coordinate count. -/
noncomputable def sourceQueryFeatures (σ : D → S) (q : R → D → ℝ) :
    Matrix (R × D) (R × S × R) ℝ := fun ri c =>
  (if ri.1 = c.1 then 1 else 0) * (if σ ri.2 = c.2.1 then 1 else 0) * q c.2.2 ri.2

noncomputable def sourceCrossCoefficients {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) : Matrix (R × S × R) (R × D) ℝ :=
  fun c tj => (if c.2.2 = tj.1 then 1 else 0) * q c.1 tj.2 *
    speciesCovarianceHessian γ (speciesQueryOverlap σ q c.1 tj.1) c.2.1 (σ tj.2)

theorem sourceCrossCovariance_feature_factorization {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    sourceCrossCovariance q (fun w => γ (σ ∘ w)) =
      sourceQueryFeatures σ q * sourceCrossCoefficients σ q γ := by
  ext ⟨r,i⟩ ⟨t,j⟩
  rw [sourceCrossCovariance_species_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, sourceQueryFeatures,
    sourceCrossCoefficients, mul_assoc]

noncomputable def sourceQuerySpace (σ : D → S) (q : R → D → ℝ) :
    Submodule ℝ (R × D → ℝ) := LinearMap.range (sourceQueryFeatures σ q).mulVecLin

theorem sourceCrossCovariance_range {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    LinearMap.range (sourceCrossCovariance q (fun w => γ (σ ∘ w))).mulVecLin ≤
      sourceQuerySpace σ q := by
  rw [sourceCrossCovariance_feature_factorization, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem sourceQuerySpace_finrank (σ : D → S) (q : R → D → ℝ) :
    Module.finrank ℝ (sourceQuerySpace σ q) ≤ Fintype.card S * (Fintype.card R)^2 := by
  have h := (sourceQueryFeatures σ q).mulVecLin.finrank_range_le
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h
  convert h using 1 <;> ring

theorem sourceCrossCovariance_finrank {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    Module.finrank ℝ (LinearMap.range
      (sourceCrossCovariance q (fun w => γ (σ ∘ w))).mulVecLin) ≤
      Fintype.card S * (Fintype.card R)^2 :=
  le_trans (Submodule.finrank_mono (sourceCrossCovariance_range σ q γ))
    (sourceQuerySpace_finrank σ q)

theorem sourceQueryFeatures_transpose_mulVec (σ : D → S) (q : R → D → ℝ)
    (z : R × D → ℝ) (r : R) (s : S) (t : R) :
    (sourceQueryFeatures σ q).transpose.mulVec z (r,s,t) =
      speciesInner σ s (q t) (fun i => z (r,i)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · simp [sourceQueryFeatures, speciesInner, mul_assoc]
  · intro a ha har
    simp [sourceQueryFeatures, har]
  · simp

omit [DecidableEq R] in
theorem sourceCrossCovariance_transpose {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) :
    (sourceCrossCovariance q γ).transpose = sourceCrossCovariance q γ := by
  have hm : (sourceResponseCovariance q γ).transpose = sourceResponseCovariance q γ := by
    simp [sourceResponseCovariance, Matrix.transpose_mul]
  have hd : (sourceDiagonalCovariance q γ).transpose = sourceDiagonalCovariance q γ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (sourceDiagonalCovariance_posSemidef q γ).isHermitian
  have he : sourceCrossCovariance q γ = sourceResponseCovariance q γ - sourceDiagonalCovariance q γ := by
    rw [sourceResponseCovariance_split]
    abel
  rw [he, Matrix.transpose_sub, hm, hd]

theorem sourceCrossCovariance_annihilates {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : R × D → ℝ)
    (hz : ∀ r s t, speciesInner σ s (q t) (fun i => z (r,i)) = 0) :
    (sourceCrossCovariance q (fun w => γ (σ ∘ w))).mulVec z = 0 := by
  have hu : (sourceQueryFeatures σ q).transpose.mulVec z = 0 := by
    funext ⟨r,s,t⟩
    rw [sourceQueryFeatures_transpose_mulVec, hz]
    rfl
  rw [← sourceCrossCovariance_transpose q (fun w => γ (σ ∘ w)),
    sourceCrossCovariance_feature_factorization, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

end SpeciesFiniteRank
end AmpLean
