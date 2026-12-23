import AmpLean.SourceInnovationSqrt

/-! A finite-rank bound for the difference of the actual principal square roots. -/

namespace AmpLean

theorem matrix_rank_le_of_kernel_imp {D C : Type*} [Fintype D] [Fintype C]
    (A : Matrix D D ℝ) (U : Matrix D C ℝ)
    (h : ∀ z, U.transpose.mulVec z = 0 → A.mulVec z = 0) :
    A.rank ≤ Fintype.card C := by
  have hk : LinearMap.ker U.transpose.mulVecLin ≤ LinearMap.ker A.mulVecLin := h
  have hd := Submodule.finrank_mono hk
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hU := U.transpose.mulVecLin.finrank_range_add_finrank_ker
  have he : A.rank ≤ U.transpose.rank := by
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.range U.transpose.mulVecLin)
    omega
  rw [Matrix.rank_transpose] at he
  exact he.trans U.rank_le_card_width

section InnovationRank
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

noncomputable def sourceNewQueryFeatures (σ : D → S) (q : Option R → D → ℝ) :
    Matrix D (S × Option R) ℝ := fun i sr => if σ i = sr.1 then q sr.2 i else 0

theorem sourceNewQueryFeatures_transpose_mulVec (σ : D → S)
    (q : Option R → D → ℝ) (z : D → ℝ) (s : S) (r : Option R) :
    (sourceNewQueryFeatures σ q).transpose.mulVec z (s,r) = speciesInner σ s (q r) z := by
  simp [Matrix.mulVec, dotProduct, sourceNewQueryFeatures, speciesInner, ite_mul]

theorem sourceInnovationSqrt_rank {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))))
    (hD : (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef) :
    ((sourceInnovationCovariance_posSemidef q (fun w => γ (σ ∘ w)) hM).sqrt -
      (sourceInnovationDiagonal_posSemidef σ q γ hD).sqrt).rank ≤
      Fintype.card S * (Fintype.card R + 1) := by
  have h := matrix_rank_le_of_kernel_imp
    ((sourceInnovationCovariance_posSemidef q (fun w => γ (σ ∘ w)) hM).sqrt -
      (sourceInnovationDiagonal_posSemidef σ q γ hD).sqrt) (sourceNewQueryFeatures σ q)
    (by
      intro z hz
      rw [Matrix.sub_mulVec, sub_eq_zero]
      apply sourceInnovationSqrt_mulVec_orthogonal σ q γ hM hD z
      intro r s
      have h := congrFun hz (s,r)
      simpa only [sourceNewQueryFeatures_transpose_mulVec, Pi.zero_apply] using h)
  simpa only [Fintype.card_prod, Fintype.card_option] using h

end InnovationRank
end AmpLean
