import AmpLean.FiniteSourceInnovation
import AmpLean.SourceInnovationEnergy
import AmpLean.SourceInnovationUpperBounds

/-! Finite-rank square-root comparison under the manuscript's original query
Gram bounds. Constants depend on the fixed degree, amplitude and Gram bounds,
not on the ambient dimension. No source row-law limit is asserted here. -/

namespace AmpLean
open MeasureTheory
section FiniteInnovationCoupling
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem finiteSourceInnovation_frobenius_bound {p : ℕ} (hp : 3 ≤ p)
    (σ : D → S) (F : Matrix D (Option R) ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) -
      a • (1 : Matrix (Option R) (Option R) ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix (Option R) (Option R) ℝ) -
      (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    let q := fun r i => normalizedQueryMatrix F i r
    let C₁ := (p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2
    let C₂ := (p : ℝ) * γmax^2 * b^(p-1)
    ∃ hSigma : (sourceInnovationCovariance q (fun w => γ (σ ∘ w))).PosSemidef,
      ∃ hV : (Matrix.diagonal (fun i => sourceInnovationVariance σ q γ (σ i))).PosSemidef,
        (∑ i, ∑ j, (hSigma.sqrt i j - hV.sqrt i j)^2) ≤
          (Fintype.card S * (Fintype.card R + 1) : ℝ) * (2 * (C₁ + C₂)) := by
  dsimp only
  let q := fun r i => normalizedQueryMatrix F i r
  let Fold := F.submatrix id some
  have hLo : ((Fintype.card D : ℝ)⁻¹ • (Fold.transpose * Fold) - a • (1 : Matrix R R ℝ)).PosSemidef := by
    have h := hFL.submatrix some
    have he : (((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) -
        a • (1 : Matrix (Option R) (Option R) ℝ)).submatrix some some) =
        (Fintype.card D : ℝ)⁻¹ • (Fold.transpose * Fold) - a • (1 : Matrix R R ℝ) := by
      ext r t
      simp [Matrix.submatrix_apply, Matrix.one_apply, Fold, Matrix.mul_apply]
    rwa [he] at h
  have hUp : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (Fold.transpose * Fold)).PosSemidef := by
    have h := hFU.submatrix some
    have he : ((b • (1 : Matrix (Option R) (Option R) ℝ) -
        (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).submatrix some some) =
        b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (Fold.transpose * Fold) := by
      ext r t
      simp [Matrix.submatrix_apply, Matrix.one_apply, Fold, Matrix.mul_apply]
    rwa [he] at h
  have hM := (finiteSourceResponseCovariance_posDef hp Fold a b ha hab hLo hUp
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ _)).isUnit
  have hD := finiteSourceDiagonalCovariance_posDef (by omega : 2 ≤ p) Fold a b ha hab hLo hUp
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ _)
  simp only [finiteSourceResponseCovariance, finiteSourceResponse_normalized] at hM
  simp only [finiteSourceDiagonalCovariance] at hD
  change IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))) at hM
  change (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef at hD
  have h₁ := (finiteSourceResponseCovariance_d3_operator_bounds hp F a b ha hab hFL hFU
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ _)).2
  have h₂ := (finiteSourceDiagonalCovariance_operator_bounds (by omega : 2 ≤ p) F a b
    ha.le (le_trans ha.le hab) hFL hFU (fun w => γ (σ ∘ w)) γmin γmax hmin.le (fun w => hγ _)).2
  simp only [finiteSourceResponseCovariance, finiteSourceResponse_normalized] at h₁
  simp only [finiteSourceDiagonalCovariance] at h₂
  have hC : 0 ≤ (p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2 +
      (p : ℝ) * γmax^2 * b^(p-1) := by
    have hb : 0 ≤ b := le_trans ha.le hab
    positivity
  refine ⟨sourceInnovationCovariance_posSemidef q _ hM,
    sourceInnovationDiagonal_posSemidef σ q γ hD, ?_⟩
  exact sourceInnovationSqrt_frobenius_bound σ q γ hM hD _ _ hC
    (sourceInnovationCovariance_upper q _ _ h₁) (sourceInnovationDiagonal_upper σ q γ _ h₂)

theorem finiteSourceInnovation_gaussian_comparison {p : ℕ} (hp : 3 ≤ p)
    (σ : D → S) (F : Matrix D (Option R) ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) -
      a • (1 : Matrix (Option R) (Option R) ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix (Option R) (Option R) ℝ) -
      (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    let q := fun r i => normalizedQueryMatrix F i r
    let C := (Fintype.card S * (Fintype.card R + 1) : ℝ) *
      (2 * ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2 +
        (p : ℝ) * γmax^2 * b^(p-1)))
    ∃ hSigma : (sourceInnovationCovariance q (fun w => γ (σ ∘ w))).PosSemidef,
      ∃ hV : (Matrix.diagonal (fun i => sourceInnovationVariance σ q γ (σ i))).PosSemidef,
        (∫ g, (∑ i, (hSigma.sqrt.mulVec g i - hV.sqrt.mulVec g i)^2)
          ∂standardGaussianVector D) ≤ C ∧
        ∀ ε : ℝ, 0 < ε → (standardGaussianVector D).real
          {g | ε ≤ (∑ i, (hSigma.sqrt.mulVec g i - hV.sqrt.mulVec g i)^2) / (Fintype.card D : ℝ)} ≤
          C / ((Fintype.card D : ℝ) * ε) := by
  dsimp only
  obtain ⟨hSigma, hV, he⟩ := finiteSourceInnovation_frobenius_bound hp σ F a b ha hab hFL hFU
    γ γmin γmax hmin hγ
  refine ⟨hSigma, hV, ?_, ?_⟩
  · rw [psdGaussian_coupling_energy]
    exact he
  · intro ε hε
    have hd : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (psdGaussian_coupling_normalized_tail _ _ hSigma hV _ ε hd hε).trans
      (div_le_div_of_nonneg_right he (mul_nonneg hd.le hε.le))

end FiniteInnovationCoupling
end AmpLean
