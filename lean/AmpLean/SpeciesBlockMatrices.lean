import AmpLean.SourceSpeciesOperators

/-! Coordinate-diagonal, species-constant history matrices and their inverses. -/

namespace AmpLean
section SpeciesBlocks
variable {D R T U S : Type*} [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype T] [Fintype U]

noncomputable def speciesBlock (σ : D → S) (K : S → Matrix R T ℝ) :
    Matrix (R × D) (T × D) ℝ := fun ri tj =>
  if ri.2 = tj.2 then K (σ ri.2) ri.1 tj.1 else 0

theorem speciesBlock_mul (σ : D → S) (K : S → Matrix R T ℝ)
    (L : S → Matrix T U ℝ) :
    speciesBlock σ K * speciesBlock σ L = speciesBlock σ (fun s => K s * L s) := by
  ext ⟨r,i⟩ ⟨u,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, speciesBlock]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

theorem speciesBlock_one (σ : D → S) :
    speciesBlock σ (fun _ => (1 : Matrix R R ℝ)) = 1 := by
  ext ⟨r,i⟩ ⟨t,j⟩
  simp [speciesBlock, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem speciesBlock_transpose (σ : D → S) (K : S → Matrix R T ℝ) :
    (speciesBlock σ K).transpose = speciesBlock σ (fun s => (K s).transpose) := by
  ext ⟨t,i⟩ ⟨r,j⟩
  by_cases hij : i = j
  · subst j
    simp [speciesBlock]
  · simp [speciesBlock, hij, Ne.symm hij]

theorem speciesBlock_mulVec (σ : D → S) (K : S → Matrix R T ℝ)
    (z : T × D → ℝ) (r : R) (i : D) :
    (speciesBlock σ K).mulVec z (r,i) = ∑ t : T, K (σ i) r t * z (t,i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, speciesBlock]

theorem speciesBlock_inverse (σ : D → S) (K : S → Matrix R R ℝ)
    (hK : ∀ i : D, IsUnit (K (σ i))) :
    (speciesBlock σ K)⁻¹ = speciesBlock σ (fun s => (K s)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [speciesBlock_mul]
  calc
    speciesBlock σ (fun s => (K s)⁻¹ * K s) = speciesBlock σ (fun _ => 1) := by
      ext ⟨r,i⟩ ⟨t,j⟩
      simp only [speciesBlock]
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hK i))]
    _ = 1 := speciesBlock_one σ

theorem speciesBlock_coordinate_posDef (σ : D → S) (K : S → Matrix R R ℝ)
    (hK : (speciesBlock σ K).PosDef) (i : D) : (K (σ i)).PosDef := by
  constructor
  · simpa [speciesBlock, Matrix.submatrix] using hK.1.submatrix (fun r : R => (r,i))
  · intro z hz
    let v : R × D → ℝ := fun ri => if ri.2 = i then z ri.1 else 0
    have hv : v ≠ 0 := by
      intro he
      apply hz
      funext r
      have := congrFun he (r,i)
      simpa [v] using this
    have h := hK.2 v hv
    simpa [v, dotProduct, Fintype.sum_prod_type, speciesBlock_mulVec,
      Matrix.mulVec, speciesBlock, star_trivial] using h

end SpeciesBlocks
end AmpLean
