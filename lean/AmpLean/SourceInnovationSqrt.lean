import AmpLean.SourceInnovationPSD
import AmpLean.PositiveSqrtRestriction

/-! Equality of the actual innovation and species-diagonal principal square
roots on the enlarged query orthogonal complement. -/

namespace AmpLean
section InnovationSqrt
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

def speciesRestriction (σ : D → S) (s : S) (z : D → ℝ) : D → ℝ :=
  fun i => if σ i = s then z i else 0

theorem sum_speciesRestriction (σ : D → S) (z : D → ℝ) :
    ∑ s, speciesRestriction σ s z = z := by
  ext i
  simp [speciesRestriction]

theorem speciesRestriction_preserves_orthogonal (σ : D → S) (s : S)
    (x z : D → ℝ) (hz : ∀ t, speciesInner σ t x z = 0) :
    ∀ t, speciesInner σ t x (speciesRestriction σ s z) = 0 := by
  intro t
  have h := speciesInner_species_mul σ t (fun a => if a = s then 1 else 0) x z
  simpa [speciesRestriction, hz] using h

theorem psd_sqrt_species_action (A : Matrix D D ℝ) (hA : A.PosSemidef)
    (σ : D → S) (v : S → ℝ) (hv : ∀ i, 0 ≤ v (σ i)) (z : D → ℝ)
    (hz : ∀ s, A.mulVec (speciesRestriction σ s z) = v s • speciesRestriction σ s z) :
    hA.sqrt.mulVec z = fun i => Real.sqrt (v (σ i)) * z i := by
  have hs (s : S) : hA.sqrt.mulVec (speciesRestriction σ s z) =
      Real.sqrt (v s) • speciesRestriction σ s z := by
    by_cases he : ∃ i, σ i = s
    · obtain ⟨i, rfl⟩ := he
      exact psd_sqrt_eigenvector A hA _ (hv i) _ (hz (σ i))
    · have hzero : speciesRestriction σ s z = 0 := by
        ext i
        simp [speciesRestriction, show σ i ≠ s from fun h => he ⟨i,h⟩]
      rw [hzero, Matrix.mulVec_zero, smul_zero]
  calc
    hA.sqrt.mulVec z = hA.sqrt.mulVec (∑ s, speciesRestriction σ s z) := by
      rw [sum_speciesRestriction]
    _ = ∑ s, Real.sqrt (v s) • speciesRestriction σ s z := by
      change hA.sqrt.mulVecLin (∑ s, speciesRestriction σ s z) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun s _ => hs s)
    _ = _ := by ext i; simp [speciesRestriction]

theorem sourceInnovationSqrt_mulVec_orthogonal {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hM : IsUnit (sourceResponseCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))))
    (hD : (sourceDiagonalCovariance (fun r => q (some r)) (fun w => γ (σ ∘ w))).PosDef)
    (z : D → ℝ) (hz : ∀ r s, speciesInner σ s (q r) z = 0) :
    (sourceInnovationCovariance_posSemidef q (fun w => γ (σ ∘ w)) hM).sqrt.mulVec z =
      (sourceInnovationDiagonal_posSemidef σ q γ hD).sqrt.mulVec z := by
  have hv : ∀ i, 0 ≤ sourceInnovationVariance σ q γ (σ i) := by
    have hd := hD
    rw [sourceOldDiagonal_speciesBlock] at hd
    exact fun i => sourceInnovationVariance_nonneg σ q γ i
      (speciesBlock_coordinate_posDef σ _ hd i).isUnit
  have hs (s : S) : (sourceInnovationCovariance q (fun w => γ (σ ∘ w))).mulVec
      (speciesRestriction σ s z) = sourceInnovationVariance σ q γ s • speciesRestriction σ s z := by
    rw [sourceInnovationCovariance_mulVec_orthogonal σ q γ hM hD _
      (fun r => speciesRestriction_preserves_orthogonal σ s (q r) z (hz r))]
    ext i
    by_cases hi : σ i = s <;> simp [speciesRestriction, hi]
  rw [psd_sqrt_species_action _ _ σ _ hv z hs]
  symm
  apply psd_sqrt_species_action _ _ σ _ hv z
  intro s
  ext i
  rw [Matrix.mulVec_diagonal]
  by_cases hi : σ i = s <;> simp [speciesRestriction, hi]

end InnovationSqrt
end AmpLean
