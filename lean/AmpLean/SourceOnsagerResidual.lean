import AmpLean.SourceOnsagerAlgebra
import AmpLean.SourceNormalEquations

/-! Specializing the normal-equation identity to the population reaction
gives a deterministic bound on coefficient errors. `SourceReactionProbability`
uses the joint moment limit to control these errors in probability. -/

namespace AmpLean
set_option maxHeartbeats 800000
section OnsagerResidual
variable {D R S : Type*} [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem sourceOldCross_preconditioned {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s)) :
    (sourceCrossCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))).mulVec
      ((sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec w) =
      fun li => sourceReactionVector σ q
        (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) (some li.1) li.2 := by
  funext li
  have he : ∀ z : R × D → ℝ,
      (sourceCrossPast q (fun u => γ (σ ∘ u))).mulVec z (some li.1,li.2) =
        (sourceCrossCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))).mulVec z li := by
    intro z
    rcases li with ⟨l,i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sourceCrossPast_old]
  rw [← he]
  exact sourceCrossPast_preconditioned σ q γ w hK (some li.1) li.2

theorem source_population_normal_equation_residual {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s))
    (hM : IsUnit (sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))))
    (lam : S → ℝ) (Q : Option R → Option R → S → ℝ) (j : S → Option R → R → ℝ) :
    (sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec
        (w + fun li => sourceReactionVector σ q (sourcePopulationReaction γ lam Q j) (some li.1) li.2) -
      (sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec w =
    (sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec
      (fun li => sourceReactionVector σ q (sourcePopulationReaction γ lam Q j) (some li.1) li.2 -
        sourceReactionVector σ q
          (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) (some li.1) li.2) := by
  have hD : IsUnit (sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))) := by
    rw [sourceOldDiagonal_speciesBlock]
    exact speciesBlock_isUnit σ _ hK
  change _ = (sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec
    ((fun li => sourceReactionVector σ q (sourcePopulationReaction γ lam Q j) (some li.1) li.2) -
      (fun li => sourceReactionVector σ q
        (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) (some li.1) li.2))
  rw [← sourceOldCross_preconditioned σ q γ w hK]
  apply normal_equation_vector
    (sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))).mulVecLin
    (sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))).mulVecLin
    (sourceCrossCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u))).mulVecLin
    ((sourceResponseCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹).mulVecLin
    ((sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹).mulVecLin
  · intro v
    change (sourceResponseCovariance _ _).mulVec v = _
    rw [sourceResponseCovariance_split, Matrix.add_mulVec]
    rfl
  · intro v
    change (sourceResponseCovariance _ _)⁻¹.mulVec ((sourceResponseCovariance _ _).mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec]
  · intro v
    change (sourceDiagonalCovariance _ _).mulVec ((sourceDiagonalCovariance _ _)⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mulVec]

theorem sourceReactionVector_sub (σ : D → S) (q : Option R → D → ℝ)
    (b c : Option R → R → S → ℝ) :
    sourceReactionVector σ q b - sourceReactionVector σ q c = sourceReactionVector σ q (b-c) := by
  funext l i
  simp only [sourceReactionVector, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- The squared reaction error is controlled by the normalized query energy.
`SourceReactionProbability` derives tightness of this energy from moment convergence. -/
theorem sourceReactionVector_sq_error (σ : D → S) (q : Option R → D → ℝ)
    (b c : Option R → R → S → ℝ) (l : Option R) (δ : ℝ)
    (hδ : ∀ r s, (b l r s - c l r s)^2 ≤ δ^2) :
    ∑ i : D, (sourceReactionVector σ q b l i - sourceReactionVector σ q c l i)^2 ≤
      (Fintype.card R : ℝ) * δ^2 * ∑ i : D, ∑ r : R, (q (some r) i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have he : sourceReactionVector σ q b l i - sourceReactionVector σ q c l i =
      ∑ r : R, q (some r) i * (b l r (σ i) - c l r (σ i)) := by
    simp only [sourceReactionVector, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r : R => q (some r) i) (fun r : R => b l r (σ i) - c l r (σ i))
  have hb : (∑ r : R, (b l r (σ i) - c l r (σ i))^2) ≤ (Fintype.card R : ℝ) * δ^2 := by
    calc
      _ ≤ ∑ _r : R, δ^2 := Finset.sum_le_sum (fun r _ => hδ r (σ i))
      _ = _ := by simp
  calc
    _ ≤ (∑ r : R, (q (some r) i)^2) * ∑ r : R, (b l r (σ i) - c l r (σ i))^2 := hc
    _ ≤ (∑ r : R, (q (some r) i)^2) * ((Fintype.card R : ℝ) * δ^2) :=
      mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg (fun r _ => sq_nonneg _))
    _ = _ := by ring

end OnsagerResidual
end AmpLean
