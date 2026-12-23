import AmpLean.GramCoercivity

/-!
The equal-slot and distinct-slot parts of the actual ordered-tensor gradient
covariance. The equal-slot part is coordinate diagonal; it is not the diagonal
of the full covariance matrix. No state-evolution limit is asserted here.
-/

namespace AmpLean
section SourceSlots
variable {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R]

/-- One differentiation position in the ordered Hamiltonian. -/
noncomputable def sourceSlotResponse {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (k : Fin p) : Matrix (R × D) (Fin p → D) ℝ :=
  fun rj i => γ i * (if i k = rj.2 then 1 else 0) *
    ∏ a ∈ Finset.univ.erase k, q rj.1 (i a)

omit [Fintype D] [Fintype R] in
theorem sourceResponse_eq_sum_slots {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) :
    sourceResponseMatrix q γ = ∑ k : Fin p, sourceSlotResponse q γ k := by
  ext rj i
  simp [sourceResponseMatrix, Matrix.sum_apply, sourceSlotResponse, Finset.mul_sum, mul_assoc]

/-- Equal differentiation positions give the coordinate-diagonal operator. -/
noncomputable def sourceDiagonalCovariance {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (R × D) ℝ :=
  ∑ k : Fin p, sourceSlotResponse q γ k * (sourceSlotResponse q γ k).transpose

/-- Distinct differentiation positions give the remaining covariance terms. -/
noncomputable def sourceCrossCovariance {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (R × D) ℝ :=
  ∑ k : Fin p, ∑ l ∈ Finset.univ.erase k,
    sourceSlotResponse q γ k * (sourceSlotResponse q γ l).transpose

omit [Fintype R] in
theorem sourceResponseCovariance_split {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) :
    sourceResponseCovariance q γ =
      sourceDiagonalCovariance q γ + sourceCrossCovariance q γ := by
  unfold sourceResponseCovariance
  rw [sourceResponse_eq_sum_slots, Matrix.transpose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  unfold sourceDiagonalCovariance sourceCrossCovariance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm

omit [Fintype R] in
theorem sourceDiagonalCovariance_off_coordinate {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (r s : R) (i j : D) (hij : i ≠ j) :
    sourceDiagonalCovariance q γ (r,i) (s,j) = 0 := by
  classical
  simp only [sourceDiagonalCovariance, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sourceSlotResponse]
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro w hw
  by_cases hi : w k = i
  · have hj : w k ≠ j := by simpa [hi] using hij
    simp [hi, hij]
  · simp [hi]

theorem sourceDiagonalCovariance_posSemidef {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : (sourceDiagonalCovariance q γ).PosSemidef := by
  classical
  unfold sourceDiagonalCovariance
  have h : ∀ s : Finset (Fin p),
      (∑ k ∈ s, sourceSlotResponse q γ k * (sourceSlotResponse q γ k).transpose).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero :
        (0 : Matrix (R × D) (R × D) ℝ).PosSemidef)
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      apply Matrix.PosSemidef.add _ ih
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (sourceSlotResponse q γ k)
  exact h _

theorem sourceDiagonalCovariance_quadratic {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (z : R × D → ℝ) :
    coordInner z ((sourceDiagonalCovariance q γ).mulVec z) =
      ∑ k : Fin p, coordInner ((sourceSlotResponse q γ k).transpose.mulVec z)
        ((sourceSlotResponse q γ k).transpose.mulVec z) := by
  classical
  have h (k : Fin p) :
      coordInner z ((sourceSlotResponse q γ k * (sourceSlotResponse q γ k).transpose).mulVec z) =
      coordInner ((sourceSlotResponse q γ k).transpose.mulVec z)
        ((sourceSlotResponse q γ k).transpose.mulVec z) := by
    change dotProduct z ((sourceSlotResponse q γ k *
      (sourceSlotResponse q γ k).transpose).mulVec z) = dotProduct _ _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [← Finset.sum_congr rfl (fun k _ => h k)]
  simp only [sourceDiagonalCovariance, coordInner, Matrix.mulVec, dotProduct,
    Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem sourceSlotResponse_adjoint_weight {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (k : Fin p) (z : R × D → ℝ) :
    (sourceSlotResponse q γ k).transpose.mulVec z = fun w =>
      γ w * (sourceSlotResponse q (fun _ => 1) k).transpose.mulVec z w := by
  funext w
  simp [Matrix.mulVec, dotProduct, sourceSlotResponse, Finset.mul_sum, mul_assoc]

omit [Fintype D] [Fintype R] in
theorem sourceSlotResponse_unit_pure {p : ℕ} (q : R → D → ℝ)
    (k : Fin p) (r : R) (i : D) :
    sourceSlotResponse q (fun _ => 1) k (r,i) =
      pureTensor (fun a : Fin p => if a = k then (fun j => if j = i then 1 else 0) else q r) := by
  funext w
  have h := queryInsertion_eval q (fun _ j => if j = i then 1 else 0) r k w
  simpa only [sourceSlotResponse, one_mul, queryInsertion] using h.symm

omit [Fintype R] in
theorem sourceSlotResponse_unit_gram {p : ℕ} (q : R → D → ℝ)
    (k : Fin p) (r s : R) (i j : D) :
    (sourceSlotResponse q (fun _ => 1) k * (sourceSlotResponse q (fun _ => 1) k).transpose)
      (r,i) (s,j) = (if i = j then 1 else 0) * (coordInner (q r) (q s))^(p-1) := by
  change coordInner (sourceSlotResponse q (fun _ => 1) k (r,i))
    (sourceSlotResponse q (fun _ => 1) k (s,j)) = _
  rw [sourceSlotResponse_unit_pure, sourceSlotResponse_unit_pure, pureTensor_inner]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [ite_true]
  have he : (∏ a ∈ Finset.univ.erase k,
      coordInner (if a = k then (fun x => if x = i then 1 else 0) else q r)
        (if a = k then (fun x => if x = j then 1 else 0) else q s)) =
      coordInner (q r) (q s) ^ (p-1) := by
    calc
      _ = ∏ a ∈ Finset.univ.erase k, coordInner (q r) (q s) := by
        apply Finset.prod_congr rfl
        intro a ha
        simp [(Finset.mem_erase.mp ha).1]
      _ = _ := by simp
  rw [he]
  congr 1
  simp [coordInner, eq_comm]

theorem sourceDiagonalCovariance_unit_apply {p : ℕ} (q : R → D → ℝ)
    (r s : R) (i j : D) :
    sourceDiagonalCovariance (p := p) q (fun _ => 1) (r,i) (s,j) =
      (p : ℝ) * (if i = j then 1 else 0) * (coordInner (q r) (q s))^(p-1) := by
  simp only [sourceDiagonalCovariance, Matrix.sum_apply, sourceSlotResponse_unit_gram,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Actual amplitude bounds compare the diagonal operator with the unit-amplitude one. -/
theorem sourceDiagonalCovariance_amplitude_bounds {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) (z : R × D → ℝ) :
    γmin^2 * coordInner z ((sourceDiagonalCovariance (p := p) q (fun _ => 1)).mulVec z) ≤
      coordInner z ((sourceDiagonalCovariance q γ).mulVec z) ∧
    coordInner z ((sourceDiagonalCovariance q γ).mulVec z) ≤
      γmax^2 * coordInner z ((sourceDiagonalCovariance (p := p) q (fun _ => 1)).mulVec z) := by
  simp only [sourceDiagonalCovariance_quadratic, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro k hk
  · rw [sourceSlotResponse_adjoint_weight q γ]
    exact (weighted_coordinate_energy_bounds γ
      ((sourceSlotResponse q (fun _ => 1) k).transpose.mulVec z) γmin γmax hmin hγ).1
  · rw [sourceSlotResponse_adjoint_weight q γ]
    exact (weighted_coordinate_energy_bounds γ
      ((sourceSlotResponse q (fun _ => 1) k).transpose.mulVec z) γmin γmax hmin hγ).2

end SourceSlots
end AmpLean
