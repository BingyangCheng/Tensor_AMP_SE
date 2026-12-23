import AmpLean.SpeciesFiniteRank
import AmpLean.SpeciesNormalization
import AmpLean.SourceNormalEquations

/-! The actual species query subspace, covariance restrictions, and finite
normalizations. These are finite-system identities, not an SE convergence proof. -/

namespace AmpLean
section SourceSpeciesOperators
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem sourceDiagonalCovariance_species_mulVec {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : R × D → ℝ) (r : R) (i : D) :
    (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).mulVec z (r,i) =
      ∑ t : R, speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) (σ i) * z (t,i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sourceDiagonalCovariance_species_apply, mul_assoc]

theorem speciesInner_diagonal_action {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : R × D → ℝ) (r : R) (s : S) (t : R) :
    speciesInner σ s (q t)
      (fun i => (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).mulVec z (r,i)) =
      ∑ a : R, speciesCovarianceGradient γ (speciesQueryOverlap σ q r a) s *
        speciesInner σ s (q t) (fun i => z (a,i)) := by
  simp only [speciesInner, sourceDiagonalCovariance_species_mulVec, Finset.mul_sum]
  calc
    _ = ∑ i : D, ∑ a : R,
        speciesCovarianceGradient γ (speciesQueryOverlap σ q r a) s *
          (if σ i = s then q t i * z (a,i) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hs : σ i = s
      · simp only [hs, ite_true]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      · simp [hs]
    _ = _ := Finset.sum_comm

theorem sourceQueryOrthogonal_iff (σ : D → S) (q : R → D → ℝ) (z : R × D → ℝ) :
    (sourceQueryFeatures σ q).transpose.mulVec z = 0 ↔
      ∀ r s t, speciesInner σ s (q t) (fun i => z (r,i)) = 0 := by
  constructor
  · intro h r s t
    have he := congrFun h (r,s,t)
    simpa only [sourceQueryFeatures_transpose_mulVec, Pi.zero_apply] using he
  · intro h
    funext ⟨r,s,t⟩
    simpa only [sourceQueryFeatures_transpose_mulVec, Pi.zero_apply] using h r s t

theorem sourceDiagonalCovariance_preserves_query_orthogonal {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : R × D → ℝ)
    (hz : ∀ r s t, speciesInner σ s (q t) (fun i => z (r,i)) = 0) :
    ∀ r s t, speciesInner σ s (q t)
      (fun i => (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).mulVec z (r,i)) = 0 := by
  intro r s t
  rw [speciesInner_diagonal_action]
  simp only [hz, mul_zero, Finset.sum_const_zero]

theorem sourceResponseCovariance_agrees_on_query_orthogonal {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (z : R × D → ℝ)
    (hz : ∀ r s t, speciesInner σ s (q t) (fun i => z (r,i)) = 0) :
    (sourceResponseCovariance q (fun w => γ (σ ∘ w))).mulVec z =
      (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).mulVec z := by
  rw [sourceResponseCovariance_split, Matrix.add_mulVec, sourceCrossCovariance_annihilates σ q γ z hz,
    add_zero]

end SourceSpeciesOperators

/-- Invertibility and forward invariance imply inverse invariance for a
finite-dimensional submodule. -/
theorem matrix_inverse_preserves_submodule {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : IsUnit A) (W : Submodule ℝ (I → ℝ))
    (hW : ∀ z ∈ W, A.mulVec z ∈ W) (z : I → ℝ) (hz : z ∈ W) :
    A⁻¹.mulVec z ∈ W := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hA)
  have he : W.comap A.mulVecLin = W := by
    rw [LinearMap.comap_eq_sup_ker_of_disjoint hW (by rw [hker]; exact disjoint_bot_right),
      hker, sup_bot_eq]
  rw [← he]
  change A.mulVec (A⁻¹.mulVec z) ∈ W
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]
  exact hz

section SourceSpeciesInverse
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

theorem sourceDiagonalCovariance_inverse_preserves_query_orthogonal {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hD : IsUnit (sourceDiagonalCovariance q (fun w => γ (σ ∘ w)))) (z : R × D → ℝ)
    (hz : ∀ r s t, speciesInner σ s (q t) (fun i => z (r,i)) = 0) :
    ∀ r s t, speciesInner σ s (q t)
      (fun i => (sourceDiagonalCovariance q (fun w => γ (σ ∘ w)))⁻¹.mulVec z (r,i)) = 0 := by
  let W := LinearMap.ker (sourceQueryFeatures σ q).transpose.mulVecLin
  have hw : z ∈ W := (sourceQueryOrthogonal_iff σ q z).mpr hz
  have hpres : ∀ v ∈ W, (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).mulVec v ∈ W := by
    intro v hv
    apply (sourceQueryOrthogonal_iff σ q _).mpr
    exact sourceDiagonalCovariance_preserves_query_orthogonal σ q γ v
      ((sourceQueryOrthogonal_iff σ q v).mp hv)
  have h := matrix_inverse_preserves_submodule _ hD W hpres z hw
  exact (sourceQueryOrthogonal_iff σ q _).mp h

theorem sourceResponseCovariance_inverse_agrees {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ)
    (hM : IsUnit (sourceResponseCovariance q (fun w => γ (σ ∘ w))))
    (hD : IsUnit (sourceDiagonalCovariance q (fun w => γ (σ ∘ w)))) (z : R × D → ℝ)
    (hz : ∀ r s t, speciesInner σ s (q t) (fun i => z (r,i)) = 0) :
    (sourceResponseCovariance q (fun w => γ (σ ∘ w)))⁻¹.mulVec z =
      (sourceDiagonalCovariance q (fun w => γ (σ ∘ w)))⁻¹.mulVec z := by
  apply inverse_agrees_on_invariant_set
    (sourceResponseCovariance q (fun w => γ (σ ∘ w))).mulVec
    (sourceDiagonalCovariance q (fun w => γ (σ ∘ w))).mulVec
    ((sourceResponseCovariance q (fun w => γ (σ ∘ w)))⁻¹).mulVec
    ((sourceDiagonalCovariance q (fun w => γ (σ ∘ w)))⁻¹).mulVec
    {v | ∀ r s t, speciesInner σ s (q t) (fun i => v (r,i)) = 0}
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
      Matrix.one_mulVec]
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
      Matrix.one_mulVec]
  · intro v hv
    exact sourceDiagonalCovariance_inverse_preserves_query_orthogonal σ q γ hD v hv
  · intro v hv
    exact sourceResponseCovariance_agrees_on_query_orthogonal σ q γ v hv
  · exact hz

theorem finiteSourceResponseCovariance_inverse_agrees [Nonempty D] {p : ℕ} (hp : 3 ≤ p)
    (σ : D → S) (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ τ, γmin ≤ γ τ ∧ γ τ ≤ γmax) (z : R × D → ℝ)
    (hz : ∀ r s t, speciesInner σ s (fun i => normalizedQueryMatrix F i t) (fun i => z (r,i)) = 0) :
    (finiteSourceResponseCovariance F (fun w => γ (σ ∘ w)))⁻¹.mulVec z =
      (finiteSourceDiagonalCovariance F (fun w => γ (σ ∘ w)))⁻¹.mulVec z := by
  have hM := (finiteSourceResponseCovariance_posDef hp F a b ha hab hFL hFU
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ _)).isUnit
  have hD := (finiteSourceDiagonalCovariance_posDef (by omega : 2 ≤ p) F a b ha hab hFL hFU
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ _)).isUnit
  simp only [finiteSourceResponseCovariance, finiteSourceResponse_normalized,
    finiteSourceDiagonalCovariance] at hM hD ⊢
  exact sourceResponseCovariance_inverse_agrees σ (fun r i => normalizedQueryMatrix F i r) γ hM hD z hz

theorem finiteSourceCrossCovariance_finrank {p : ℕ} (σ : D → S)
    (F : Matrix D R ℝ) (γ : (Fin p → S) → ℝ) :
    Module.finrank ℝ (LinearMap.range
      (finiteSourceResponseCovariance F (fun w => γ (σ ∘ w)) -
        finiteSourceDiagonalCovariance F (fun w => γ (σ ∘ w))).mulVecLin) ≤
      Fintype.card S * (Fintype.card R)^2 := by
  rw [finiteSourceResponseCovariance_split]
  have he : finiteSourceDiagonalCovariance F (fun w => γ (σ ∘ w)) +
      sourceCrossCovariance (fun r i => normalizedQueryMatrix F i r) (fun w => γ (σ ∘ w)) -
      finiteSourceDiagonalCovariance F (fun w => γ (σ ∘ w)) =
      sourceCrossCovariance (fun r i => normalizedQueryMatrix F i r) (fun w => γ (σ ∘ w)) := by abel
  rw [he]
  exact sourceCrossCovariance_finrank σ (fun r i => normalizedQueryMatrix F i r) γ

/-- The finite covariance formula with the manuscript's 1/d_v derivative
coefficient. Species proportions and overlaps are the finite-system ones. -/
theorem finiteSourceResponseCovariance_species_derivative {p : ℕ} (σ : D → S)
    (F : Matrix D R ℝ) (γ : (Fin p → S) → ℝ)
    (hs : ∀ s, 0 < sourceSpeciesSize σ s) (r t : R) (i j : D) :
    finiteSourceResponseCovariance F (fun w => γ (σ ∘ w)) (r,i) (t,j) =
      (if i = j then 1 else 0) * speciesCovarianceGradient γ
        (fun s => sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s) (σ i) +
      (F i t * F j r / (sourceSpeciesSize σ (σ j) : ℝ)) * deriv
        (fun u : ℝ => speciesCovarianceGradient γ
          (fun s => sourceSpeciesProportion σ s *
            (finiteSpeciesOverlap σ F r t s + u * (if s = σ j then 1 else 0))) (σ i)) 0 := by
  rw [finiteSourceResponseCovariance_species σ F γ hs]
  rw [(speciesScaledGradient_derivative γ (sourceSpeciesProportion σ)
    (finiteSpeciesOverlap σ F r t) (σ i) (σ j)).deriv]
  congr 1
  have hs0 : (sourceSpeciesSize σ (σ j) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hs (σ j))
  have hc : (sourceSpeciesSize σ (σ j) : ℝ) * (sourceSpeciesSize σ (σ j) : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ hs0
  conv_rhs =>
    rw [sourceSpeciesProportion]
  simp only [div_eq_mul_inv]
  calc
    _ = ((sourceSpeciesSize σ (σ j) : ℝ) * (sourceSpeciesSize σ (σ j) : ℝ)⁻¹) *
        (F i t * F j r * (Fintype.card D : ℝ)⁻¹ * speciesCovarianceHessian γ
          (fun s => sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s) (σ i) (σ j)) := by
      rw [hc, one_mul]
    _ = _ := by ring

end SourceSpeciesInverse
end AmpLean
