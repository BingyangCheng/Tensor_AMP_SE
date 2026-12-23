import AmpLean.SourceCovarianceSplit

/-! Exact grouping of ordered tensor contractions by species labels. -/

namespace AmpLean
section SpeciesTensorContractions
variable {D S : Type*} [Fintype D] [Fintype S] [DecidableEq S]

/-- An unnormalized within-species inner product. For queries f/√d, this
equals the species proportion times the within-species normalized overlap. -/
noncomputable def speciesInner (σ : D → S) (s : S) (x y : D → ℝ) : ℝ :=
  ∑ i : D, if σ i = s then x i * y i else 0

omit [Fintype S] in
theorem speciesInner_symm (σ : D → S) (s : S) (x y : D → ℝ) :
    speciesInner σ s x y = speciesInner σ s y x := by
  simp only [speciesInner, mul_comm]

theorem species_product_grouping {p : ℕ} (σ : D → S)
    (c : (Fin p → S) → ℝ) (v : Fin p → D → ℝ) :
    (∑ w : Fin p → D, c (σ ∘ w) * ∏ a, v a (w a)) =
      ∑ τ : Fin p → S, c τ * ∏ a, ∑ i : D, if σ i = τ a then v a i else 0 := by
  classical
  have hτ (τ : Fin p → S) :
      (∏ a, ∑ i : D, if σ i = τ a then v a i else 0) =
      ∑ w : Fin p → D, if σ ∘ w = τ then ∏ a, v a (w a) else 0 := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Fintype.prod_ite_zero]
    have h : (∀ a, σ (w a) = τ a) ↔ σ ∘ w = τ := funext_iff.symm
    simp only [h]
  simp_rw [hτ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simp

theorem species_weighted_pure_inner {p : ℕ} (σ : D → S)
    (γ : (Fin p → S) → ℝ) (v w : Fin p → D → ℝ) :
    (∑ i : Fin p → D, (γ (σ ∘ i))^2 * pureTensor v i * pureTensor w i) =
      ∑ τ : Fin p → S, (γ τ)^2 * ∏ a, speciesInner σ (τ a) (v a) (w a) := by
  simpa only [pureTensor, speciesInner, Finset.prod_mul_distrib, mul_assoc] using
    species_product_grouping σ (fun τ => (γ τ)^2) (fun a i => v a i * w a i)

end SpeciesTensorContractions

section SpeciesCoordinateInner
variable {D S : Type*} [Fintype D] [DecidableEq D] [DecidableEq S]

theorem speciesInner_coordinate_left (σ : D → S) (s : S) (i : D) (y : D → ℝ) :
    speciesInner σ s (fun j => if j = i then 1 else 0) y =
      if σ i = s then y i else 0 := by
  unfold speciesInner
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem speciesInner_coordinate_right (σ : D → S) (s : S) (i : D) (x : D → ℝ) :
    speciesInner σ s x (fun j => if j = i then 1 else 0) =
      if σ i = s then x i else 0 := by
  rw [speciesInner_symm, speciesInner_coordinate_left]

theorem speciesInner_coordinates (σ : D → S) (s : S) (i j : D) :
    speciesInner σ s (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0) =
      (if i = j then 1 else 0) * (if σ i = s then 1 else 0) := by
  rw [speciesInner_coordinate_left]
  by_cases hij : i = j <;> by_cases hi : σ i = s <;> simp [hij, hi]

end SpeciesCoordinateInner
end AmpLean
