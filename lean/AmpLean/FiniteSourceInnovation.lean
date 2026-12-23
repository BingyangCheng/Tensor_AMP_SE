import AmpLean.SourceInnovationRank

/-! The principal-root restriction and rank bound under the original finite
query-Gram and positive-amplitude assumptions. Only the old queries need the
lower Gram bound for these finite conditional-covariance statements. -/

namespace AmpLean
section FiniteSourceInnovation
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem finiteSourceInnovation_sqrt_restriction {p : ℕ} (hp : 3 ≤ p)
    (σ : D → S) (F : Matrix D (Option R) ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ •
      ((F.submatrix id some).transpose * F.submatrix id some) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ •
      ((F.submatrix id some).transpose * F.submatrix id some)).PosSemidef)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    let q := fun r i => normalizedQueryMatrix F i r
    ∃ hSigma : (sourceInnovationCovariance q (fun w => γ (σ ∘ w))).PosSemidef,
      ∃ hV : (Matrix.diagonal (fun i => sourceInnovationVariance σ q γ (σ i))).PosSemidef,
        (hSigma.sqrt - hV.sqrt).rank ≤ Fintype.card S * (Fintype.card R + 1) ∧
        ∀ z, (∀ r s, speciesInner σ s (q r) z = 0) → hSigma.sqrt.mulVec z = hV.sqrt.mulVec z := by
  dsimp only
  let q := fun r i => normalizedQueryMatrix F i r
  have hM := (finiteSourceResponseCovariance_posDef hp (F.submatrix id some) a b ha hab hFL hFU
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ _)).isUnit
  have hD := finiteSourceDiagonalCovariance_posDef (by omega : 2 ≤ p)
    (F.submatrix id some) a b ha hab hFL hFU (fun w => γ (σ ∘ w))
    γmin γmax hmin (fun w => hγ _)
  simp only [finiteSourceResponseCovariance, finiteSourceResponse_normalized] at hM
  simp only [finiteSourceDiagonalCovariance] at hD
  change IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))) at hM
  change (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef at hD
  refine ⟨sourceInnovationCovariance_posSemidef q _ hM,
    sourceInnovationDiagonal_posSemidef σ q γ hD, sourceInnovationSqrt_rank σ q γ hM hD, ?_⟩
  exact fun z hz => sourceInnovationSqrt_mulVec_orthogonal σ q γ hM hD z hz

end FiniteSourceInnovation
end AmpLean
