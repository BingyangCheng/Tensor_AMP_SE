import AmpLean.SpeciesTensorContractions
import AmpLean.SpeciesPolynomial

/-! Species-kernel formulas for the actual ordered-tensor gradient covariance.
The amplitude is lifted through the coordinate labels, not assumed to satisfy
an abstract covariance decomposition. -/

namespace AmpLean
section SpeciesCovariance
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R]
  [Fintype S] [DecidableEq S]

noncomputable def speciesQueryOverlap (σ : D → S) (q : R → D → ℝ)
    (r t : R) : S → ℝ := fun s => speciesInner σ s (q r) (q t)

omit [Fintype D] [Fintype R] [Fintype S] [DecidableEq S] in
theorem sourceSlotResponse_species_pure {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (k : Fin p) (r : R) (i : D)
    (w : Fin p → D) :
    sourceSlotResponse q (fun w => γ (σ ∘ w)) k (r,i) w =
      γ (σ ∘ w) * pureTensor
        (fun a : Fin p => if a = k then (fun j => if j = i then 1 else 0) else q r) w := by
  rw [← sourceSlotResponse_unit_pure]
  simp [sourceSlotResponse, mul_assoc]

theorem sourceSlotResponse_species_gram {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (k l : Fin p)
    (r t : R) (i j : D) :
    (sourceSlotResponse q (fun w => γ (σ ∘ w)) k *
      (sourceSlotResponse q (fun w => γ (σ ∘ w)) l).transpose) (r,i) (t,j) =
    ∑ τ : Fin p → S, (γ τ)^2 * ∏ a : Fin p,
      speciesInner σ (τ a)
        (if a = k then (fun b => if b = i then 1 else 0) else q r)
        (if a = l then (fun b => if b = j then 1 else 0) else q t) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sourceSlotResponse_species_pure]
  convert species_weighted_pure_inner σ γ
    (fun a : Fin p => if a = k then (fun b => if b = i then 1 else 0) else q r)
    (fun a : Fin p => if a = l then (fun b => if b = j then 1 else 0) else q t) using 1
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem sourceSlotResponse_species_same {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (k : Fin p)
    (r t : R) (i j : D) :
    (sourceSlotResponse q (fun w => γ (σ ∘ w)) k *
      (sourceSlotResponse q (fun w => γ (σ ∘ w)) k).transpose) (r,i) (t,j) =
    (if i = j then 1 else 0) * ∑ τ : Fin p → S, (γ τ)^2 *
      (if τ k = σ i then 1 else 0) *
        ∏ a ∈ Finset.univ.erase k, speciesQueryOverlap σ q r t (τ a) := by
  rw [sourceSlotResponse_species_gram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  have he : (∏ a ∈ Finset.univ.erase k,
      speciesInner σ (τ a)
        (if a = k then (fun b => if b = i then 1 else 0) else q r)
        (if a = k then (fun b => if b = j then 1 else 0) else q t)) =
      ∏ a ∈ Finset.univ.erase k, speciesQueryOverlap σ q r t (τ a) := by
    apply Finset.prod_congr rfl
    intro a ha
    simp [(Finset.mem_erase.mp ha).1, speciesQueryOverlap]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [ite_true, speciesInner_coordinates, he]
  have hsi : (if σ i = τ k then (1 : ℝ) else 0) = if τ k = σ i then 1 else 0 := by
    simp [eq_comm]
  rw [hsi]
  ring

theorem sourceSlotResponse_species_distinct {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (k l : Fin p) (hkl : k ≠ l)
    (r t : R) (i j : D) :
    (sourceSlotResponse q (fun w => γ (σ ∘ w)) k *
      (sourceSlotResponse q (fun w => γ (σ ∘ w)) l).transpose) (r,i) (t,j) =
    q t i * q r j * ∑ τ : Fin p → S, (γ τ)^2 *
      (if τ k = σ i then 1 else 0) * (if τ l = σ j then 1 else 0) *
        ∏ a ∈ (Finset.univ.erase k).erase l, speciesQueryOverlap σ q r t (τ a) := by
  rw [sourceSlotResponse_species_gram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  have he : (∏ a ∈ (Finset.univ.erase k).erase l,
      speciesInner σ (τ a)
        (if a = k then (fun b => if b = i then 1 else 0) else q r)
        (if a = l then (fun b => if b = j then 1 else 0) else q t)) =
      ∏ a ∈ (Finset.univ.erase k).erase l, speciesQueryOverlap σ q r t (τ a) := by
    apply Finset.prod_congr rfl
    intro a ha
    have hak := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have hal := (Finset.mem_erase.mp ha).1
    simp [hak, hal, speciesQueryOverlap]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase k) _
    (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
  simp only [ite_true, hkl, Ne.symm hkl, ite_false,
    speciesInner_coordinate_left, speciesInner_coordinate_right, he]
  split_ifs <;> simp_all <;> ring

theorem sourceDiagonalCovariance_species_apply {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (r t : R) (i j : D) :
    sourceDiagonalCovariance q (fun w => γ (σ ∘ w)) (r,i) (t,j) =
      (if i = j then 1 else 0) *
        speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) (σ i) := by
  simp only [sourceDiagonalCovariance, Matrix.sum_apply, sourceSlotResponse_species_same,
    speciesCovarianceGradient, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ hτ
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem sourceCrossCovariance_species_apply {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (r t : R) (i j : D) :
    sourceCrossCovariance q (fun w => γ (σ ∘ w)) (r,i) (t,j) =
      q t i * q r j *
        speciesCovarianceHessian γ (speciesQueryOverlap σ q r t) (σ i) (σ j) := by
  simp only [sourceCrossCovariance, Matrix.sum_apply]
  have hs (k : Fin p) (l : Fin p) (hl : l ∈ Finset.univ.erase k) :=
    sourceSlotResponse_species_distinct σ q γ k l (Ne.symm (Finset.mem_erase.mp hl).1) r t i j
  rw [Finset.sum_congr rfl (fun k _ =>
    Finset.sum_congr rfl (fun l hl => hs k l hl))]
  simp only [speciesCovarianceHessian, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ hτ
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem sourceResponseCovariance_species_apply {p : ℕ} (σ : D → S)
    (q : R → D → ℝ) (γ : (Fin p → S) → ℝ) (r t : R) (i j : D) :
    sourceResponseCovariance q (fun w => γ (σ ∘ w)) (r,i) (t,j) =
      (if i = j then 1 else 0) *
        speciesCovarianceGradient γ (speciesQueryOverlap σ q r t) (σ i) +
      q t i * q r j *
        speciesCovarianceHessian γ (speciesQueryOverlap σ q r t) (σ i) (σ j) := by
  rw [sourceResponseCovariance_split]
  simp only [Matrix.add_apply, sourceDiagonalCovariance_species_apply, sourceCrossCovariance_species_apply]

end SpeciesCovariance
end AmpLean
