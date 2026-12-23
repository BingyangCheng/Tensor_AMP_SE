import Mathlib

/-! Deterministic symmetrized queries and source-response matrices.

The cubic example and order-two counterexample motivate Lemma D.2.
For an orthonormal family, the proof equates symmetrization with the full
permutation average and derives the Frobenius identity and its bounds.

The source-response calculation gives the coordinate derivative, homogeneity,
the adjoint formula and covariance bounds for orthonormal normalized queries.
`GramCoercivity` extends the bounds to general queries by polar decomposition
and tensor-power estimates under the hypotheses of Lemma D.3. -/

namespace AmpLean

/-- There is a position outside any two prescribed positions when p >= 3. -/
theorem exists_third_position {p : ℕ} (hp : 3 ≤ p) (a b : Fin p) :
    ∃ c : Fin p, c ≠ a ∧ c ≠ b := by
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let i2 : Fin p := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  have h02 : i0 ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, i2] at hv
    omega
  have h12 : i1 ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i1, i2] at hv
    omega
  by_contra h
  have hall : ∀ c : Fin p, c = a ∨ c = b := by
    intro c
    by_cases hca : c = a
    · exact Or.inl hca
    · right
      by_contra hcb
      exact h ⟨c, hca, hcb⟩
  rcases hall i0 with h0 | h0 <;>
    rcases hall i1 with h1 | h1 <;>
    rcases hall i2 with h2 | h2 <;> aesop

/-- Coordinates of a tensor word with one exceptional basis vector. -/
def insertionWord {D : Type*} {p : ℕ}
    (background exceptional : D) (slot : Fin p) : Fin p → D :=
  fun k => if k = slot then exceptional else background

/-- The disjoint-support combinatorial step used in Lemma D.2.
This is a universal statement in p and the alphabet, not a finite numerical test. -/
theorem insertionWord_unique
    {D : Type*} {p : ℕ} (hp : 3 ≤ p)
    {r j r' j' : D} {k k' : Fin p}
    (hj : j ≠ r)
    (h : insertionWord r j k = insertionWord r' j' k') :
    r = r' ∧ j = j' ∧ k = k' := by
  obtain ⟨i, hik, hik'⟩ := exists_third_position hp k k'
  have hr : r = r' := by
    have hi := congrFun h i
    simpa [insertionWord, hik, hik'] using hi
  have hk : k = k' := by
    by_contra hkk
    have hi := congrFun h k
    have hjr' : j = r' := by simpa [insertionWord, hkk] using hi
    exact hj (hjr'.trans hr.symm)
  subst r'
  subst k'
  have hjj : j = j' := by
    simpa [insertionWord] using congrFun h k
  exact ⟨rfl, hjj, rfl⟩

section CubicCoordinates

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Sum_r z_r ⊗ e_r ⊗ e_r, in standard-basis coordinates. -/
def raw3 (z : D → D → ℝ) (i j k : D) : ℝ :=
  if j = k then z j i else 0

/-- The three distinct placements in the symmetrization. -/
noncomputable def sym3 (z : D → D → ℝ) (i j k : D) : ℝ :=
  ((if j = k then z j i else 0) +
   (if i = k then z i j else 0) +
   (if i = j then z i k else 0)) / 3

omit [Fintype D] in
/-- Explicit agreement with the average over all six cubic permutations. -/
theorem sym3_permutation_average (z : D → D → ℝ) (i j k : D) :
    sym3 z i j k =
      (raw3 z i j k + raw3 z i k j + raw3 z j i k +
       raw3 z j k i + raw3 z k i j + raw3 z k j i) / 6 := by
  by_cases hij : i = j <;>
    by_cases hik : i = k <;>
    by_cases hjk : j = k <;>
    simp_all [sym3, raw3, eq_comm] <;> ring

def totalEnergy (z : D → D → ℝ) : ℝ := ∑ i, ∑ j, (z i j) ^ 2

def diagonalEnergy (z : D → D → ℝ) : ℝ := ∑ i, (z i i) ^ 2

def offDiagonalEnergy (z : D → D → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (z i j) ^ 2

noncomputable def tensorSq3 (z : D → D → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (sym3 z i j k) ^ 2

omit [Fintype D] in
/-- A pointwise identity separating the repeated-index patterns. -/
theorem sym3_square_expansion (z : D → D → ℝ) (i j k : D) :
    9 * (sym3 z i j k) ^ 2 =
      (if j = k then (z j i) ^ 2 else 0) +
      (if i = k then (z i j) ^ 2 else 0) +
      (if i = j then (z i k) ^ 2 else 0) +
      (if i = j ∧ j = k then 6 * (z i i) ^ 2 else 0) := by
  by_cases hij : i = j <;>
    by_cases hik : i = k <;>
    by_cases hjk : j = k <;>
    simp_all [sym3] <;> ring

/-- Cubic norm identity, before splitting diagonal/off-diagonal energies. -/
theorem sym3_norm_identity (z : D → D → ℝ) :
    tensorSq3 z = totalEnergy z / 3 + 2 * diagonalEnergy z / 3 := by
  have ha :
      (∑ i, ∑ j, ∑ k, if j = k then (z j i) ^ 2 else 0) =
        totalEnergy z := by
    calc
      _ = ∑ i, ∑ j, (z j i) ^ 2 := by simp
      _ = totalEnergy z := by
        unfold totalEnergy
        exact Finset.sum_comm
  have hb :
      (∑ i, ∑ j, ∑ k, if i = k then (z i j) ^ 2 else 0) =
        totalEnergy z := by simp [totalEnergy]
  have hc :
      (∑ i, ∑ j, ∑ k, if i = j then (z i k) ^ 2 else 0) =
        totalEnergy z := by
    calc
      _ = ∑ i, ∑ j, if i = j then (∑ k, (z i k) ^ 2) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : i = j <;> simp [h]
      _ = totalEnergy z := by simp [totalEnergy]
  have hd :
      (∑ i, ∑ j, ∑ k, if i = j ∧ j = k then 6 * (z i i) ^ 2 else 0) =
        6 * diagonalEnergy z := by
    calc
      _ = ∑ i, ∑ j, if i = j then 6 * (z i i) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : i = j
        · subst j
          simp
        · simp [h]
      _ = 6 * diagonalEnergy z := by simp [diagonalEnergy, Finset.mul_sum]
  have hsum :
      9 * tensorSq3 z =
        (∑ i, ∑ j, ∑ k, if j = k then (z j i) ^ 2 else 0) +
        (∑ i, ∑ j, ∑ k, if i = k then (z i j) ^ 2 else 0) +
        (∑ i, ∑ j, ∑ k, if i = j then (z i k) ^ 2 else 0) +
        (∑ i, ∑ j, ∑ k, if i = j ∧ j = k then 6 * (z i i) ^ 2 else 0) := by
    simp only [tensorSq3, Finset.mul_sum, sym3_square_expansion,
      Finset.sum_add_distrib]
  rw [ha, hb, hc, hd] at hsum
  linarith

/-- Separating the diagonal and off-diagonal squared coefficients. -/
theorem energy_decomposition (z : D → D → ℝ) :
    totalEnergy z = diagonalEnergy z + offDiagonalEnergy z := by
  have hp (i j : D) :
      (z i j) ^ 2 =
        (if i = j then (z i i) ^ 2 else 0) +
        (if i = j then 0 else (z i j) ^ 2) := by
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  calc
    totalEnergy z =
        ∑ i, ∑ j, ((if i = j then (z i i) ^ 2 else 0) +
                   (if i = j then 0 else (z i j) ^ 2)) := by
      unfold totalEnergy
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hp i j
    _ = diagonalEnergy z + offDiagonalEnergy z := by
      simp [diagonalEnergy, offDiagonalEnergy, Finset.sum_add_distrib]

/-- The exact displayed identity of Lemma D.2 for p=3 in standard coordinates. -/
theorem d2_cubic_coordinate_identity (z : D → D → ℝ) :
    tensorSq3 z = diagonalEnergy z + (1 / 3 : ℝ) * offDiagonalEnergy z := by
  rw [sym3_norm_identity, energy_decomposition]
  ring

/-- The lower/upper energy bounds in the same cubic coordinate model. -/
theorem d2_cubic_coordinate_bounds (z : D → D → ℝ) :
    totalEnergy z / 3 ≤ tensorSq3 z ∧ tensorSq3 z ≤ totalEnergy z := by
  have hdiag : 0 ≤ diagonalEnergy z := by
    unfold diagonalEnergy
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsub : diagonalEnergy z ≤ totalEnergy z := by
    unfold diagonalEnergy totalEnergy
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun j hj => sq_nonneg (z i j)) (Finset.mem_univ i)
  rw [sym3_norm_identity]
  constructor <;> linarith

end CubicCoordinates

/-- Nonzero skew-symmetric two-dimensional input. -/
def skew2 (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- This shows why the same coercivity assertion cannot include degree two. -/
theorem degree_two_skew_symmetrizes_to_zero :
    (fun i j : Fin 2 => (skew2 i j + skew2 j i) / 2) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [skew2]

theorem degree_two_skew_is_nonzero : skew2 ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [skew2] at h01

section GeneralDegree
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq R]

/-- Ordinary real coordinate inner product; for tensor words this is Frobenius. -/
noncomputable def coordInner (x y : D → ℝ) : ℝ := ∑ i, x i * y i

/-- Ordered coordinates of the tensor product of its p vector arguments. -/
noncomputable def pureTensor {p : ℕ} (v : Fin p → D → ℝ)
    (i : Fin p → D) : ℝ := ∏ a, v a (i a)

/-- Insert z_r in one slot, with e_r in every other slot. -/
noncomputable def queryInsertion {p : ℕ} (e z : R → D → ℝ)
    (r : R) (k : Fin p) : (Fin p → D) → ℝ :=
  pureTensor (fun a => if a = k then z r else e r)

theorem pureTensor_inner {p : ℕ} (v w : Fin p → D → ℝ) :
    coordInner (pureTensor v) (pureTensor w) =
      ∏ a, coordInner (v a) (w a) := by
  unfold coordInner pureTensor
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun a j => v a j * w a j)).symm

omit [Fintype R] in
theorem queryInsertion_inner {p : ℕ} (hp : 3 ≤ p)
    (e z : R → D → ℝ)
    (he : ∀ r s, coordInner (e r) (e s) = if r = s then 1 else 0)
    (r s : R) (k l : Fin p) :
    coordInner (queryInsertion e z r k) (queryInsertion e z s l) =
      if r = s then
        if k = l then coordInner (z r) (z r)
        else (coordInner (z r) (e r)) ^ 2
      else 0 := by
  classical
  unfold queryInsertion
  rw [pureTensor_inner]
  by_cases hrs : r = s
  · subst s
    simp only [ite_true]
    by_cases hkl : k = l
    · subst l
      simp only [ite_true]
      calc
        _ = ∏ a : Fin p, if a = k then coordInner (z r) (z r) else 1 := by
          apply Finset.prod_congr rfl
          intro a ha
          by_cases hak : a = k <;> simp [hak, he]
        _ = _ := by simp
    · simp only [hkl, ite_false]
      have hsym : coordInner (e r) (z r) = coordInner (z r) (e r) := by
        simp [coordInner, mul_comm]
      calc
        _ = ∏ a : Fin p,
            (if a = k then coordInner (z r) (e r) else 1) *
            (if a = l then coordInner (z r) (e r) else 1) := by
          apply Finset.prod_congr rfl
          intro a ha
          by_cases hak : a = k <;> by_cases hal : a = l <;>
            simp_all [he]
        _ = _ := by rw [Finset.prod_mul_distrib]; simp [pow_two]
  · simp only [hrs, ite_false]
    obtain ⟨a, hak, hal⟩ := exists_third_position hp k l
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [hak, hal, he, hrs]

theorem coordInner_sum {A B : Type*} [Fintype A] [Fintype B]
    (v : A → D → ℝ) (w : B → D → ℝ) :
    coordInner (fun i => ∑ a, v a i) (fun i => ∑ b, w b i) =
      ∑ a, ∑ b, coordInner (v a) (w b) := by
  simp only [coordInner, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  exact Finset.sum_comm

/-- Average over insertion slots, summed over queries.
`querySym_permutation_average` identifies it with full permutation symmetrization. -/
noncomputable def querySym {p : ℕ} (e z : R → D → ℝ)
    (i : Fin p → D) : ℝ :=
  (∑ a : R × Fin p, queryInsertion e z a.1 a.2 i) / p

theorem sum_ite_distinguished {p : ℕ} (k : Fin p) (A B : ℝ) :
    (∑ l : Fin p, if k = l then A else B) = A + (p - 1) * B := by
  have heq (l : Fin p) : (if k = l then A else B) =
      (if k = l then A - B else 0) + B := by
    by_cases h : k = l <;> simp [h]
  simp_rw [heq, Finset.sum_add_distrib]
  simp
  ring

theorem d2_orthonormal_energy_identity {p : ℕ} (hp : 3 ≤ p)
    (e z : R → D → ℝ)
    (he : ∀ r s, coordInner (e r) (e s) = if r = s then 1 else 0) :
    coordInner (querySym (p := p) e z) (querySym (p := p) e z) =
      (∑ r, coordInner (z r) (z r)) / p +
      ((p - 1 : ℝ) / p) * ∑ r, (coordInner (z r) (e r)) ^ 2 := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hscale : coordInner (querySym (p := p) e z) (querySym (p := p) e z) =
      coordInner (fun i => ∑ a : R × Fin p, queryInsertion e z a.1 a.2 i)
        (fun i => ∑ a : R × Fin p, queryInsertion e z a.1 a.2 i) / (p : ℝ)^2 := by
    unfold querySym coordInner
    conv_rhs => rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hscale, coordInner_sum]
  simp only [Fintype.sum_prod_type, queryInsertion_inner hp e z he]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
  simp_rw [sum_ite_distinguished]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem permutation_slot_average {p : ℕ} (k : Fin p) (f : Fin p → ℝ) :
    (∑ σ : Equiv.Perm (Fin p), f (σ k)) / Fintype.card (Equiv.Perm (Fin p)) =
      (∑ a, f a) / p := by
  have hconstant (l : Fin p) :
      (∑ σ : Equiv.Perm (Fin p), f (σ l)) = ∑ σ : Equiv.Perm (Fin p), f (σ k) := by
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap k l))
      (fun σ : Equiv.Perm (Fin p) => f (σ k))
  have hdouble : (p : ℝ) * (∑ σ : Equiv.Perm (Fin p), f (σ k)) =
      (Fintype.card (Equiv.Perm (Fin p)) : ℝ) * ∑ a, f a := by
    calc
      _ = ∑ a : Fin p, ∑ σ : Equiv.Perm (Fin p), f (σ a) := by
        simp_rw [hconstant]; simp
      _ = ∑ σ : Equiv.Perm (Fin p), ∑ a : Fin p, f (σ a) := Finset.sum_comm
      _ = _ := by simp_rw [Equiv.sum_comp]; simp
  have hp0 : (p : ℝ) ≠ 0 := by
    have hk := k.isLt
    exact_mod_cast (by omega : p ≠ 0)
  have hc0 : (Fintype.card (Equiv.Perm (Fin p)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hc0 hp0).mpr
  nlinarith [hdouble]

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem queryInsertion_permute {p : ℕ} (e z : R → D → ℝ)
    (r : R) (k : Fin p) (σ : Equiv.Perm (Fin p)) (i : Fin p → D) :
    queryInsertion e z r k (fun a => i (σ a)) = queryInsertion e z r (σ k) i := by
  unfold queryInsertion pureTensor
  apply Fintype.prod_equiv σ
  intro a
  simp

omit [Fintype D] [DecidableEq R] in
theorem querySym_permutation_average {p : ℕ} (k : Fin p)
    (e z : R → D → ℝ) (i : Fin p → D) :
    querySym e z i =
      (∑ σ : Equiv.Perm (Fin p), ∑ r, queryInsertion e z r k (fun a => i (σ a))) /
        Fintype.card (Equiv.Perm (Fin p)) := by
  simp_rw [queryInsertion_permute]
  symm
  calc
    _ = (∑ r, ∑ σ : Equiv.Perm (Fin p), queryInsertion e z r (σ k) i) /
        Fintype.card (Equiv.Perm (Fin p)) := by rw [Finset.sum_comm]
    _ = ∑ r, (∑ σ : Equiv.Perm (Fin p), queryInsertion e z r (σ k) i) /
        Fintype.card (Equiv.Perm (Fin p)) := Finset.sum_div _ _ _
    _ = ∑ r, (∑ a, queryInsertion e z r a i) / p := by
      apply Finset.sum_congr rfl
      intro r hr
      exact permutation_slot_average k (fun a => queryInsertion e z r a i)
    _ = querySym e z i := by simp [querySym, Fintype.sum_prod_type, Finset.sum_div]

theorem d2_orthonormal_energy_bounds {p : ℕ} (hp : 3 ≤ p)
    (e z : R → D → ℝ)
    (he : ∀ r s, coordInner (e r) (e s) = if r = s then 1 else 0) :
    (∑ r, coordInner (z r) (z r)) / p ≤
        coordInner (querySym (p := p) e z) (querySym (p := p) e z) ∧
      coordInner (querySym (p := p) e z) (querySym (p := p) e z) ≤
        ∑ r, coordInner (z r) (z r) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have ha : 0 ≤ (p - 1 : ℝ) / p := div_nonneg (by linarith) (by linarith)
  have hd : 0 ≤ ∑ r, (coordInner (z r) (e r)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hde : (∑ r, (coordInner (z r) (e r)) ^ 2) ≤
      ∑ r, coordInner (z r) (z r) := by
    apply Finset.sum_le_sum
    intro r hr
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z r) (e r)
    have he1 : (∑ i, (e r i)^2) = 1 := by
      simpa [coordInner, pow_two] using he r r
    rw [he1, mul_one] at hcs
    simpa [coordInner, pow_two] using hcs
  rw [d2_orthonormal_energy_identity hp e z he]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha hd)
  · calc
      _ ≤ (∑ r, coordInner (z r) (z r)) / p +
          ((p - 1 : ℝ) / p) * ∑ r, coordInner (z r) (z r) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hde ha) _
      _ = _ := by field_simp; ring

theorem coordInner_eq_euclidean (x y : EuclideanSpace ℝ D) :
    coordInner (fun i => x i) (fun i => y i) = @inner ℝ _ _ x y := by
  simp [coordInner, PiLp.inner_apply, mul_comm]

/-- D.2 for arbitrary degree and arbitrary orthonormal families, without extending a basis. -/
theorem d2_orthonormal_frobenius_identity {p : ℕ} (hp : 3 ≤ p)
    (e z : R → EuclideanSpace ℝ D) (he : Orthonormal ℝ e) :
    ‖(WithLp.equiv 2 _).symm (querySym (p := p) (fun r i => e r i) (fun r i => z r i))‖ ^ 2 =
      (∑ r, ‖z r‖ ^ 2) / p +
      ((p - 1 : ℝ) / p) * ∑ r, (@inner ℝ _ _ (z r) (e r)) ^ 2 := by
  have h := d2_orthonormal_energy_identity hp (fun r i => e r i)
    (fun r i => z r i) (by
      intro r s
      rw [coordInner_eq_euclidean]
      exact orthonormal_iff_ite.mp he r s)
  simpa only [coordInner_eq_euclidean, real_inner_self_eq_norm_sq] using h

theorem d2_orthonormal_frobenius_bounds {p : ℕ} (hp : 3 ≤ p)
    (e z : R → EuclideanSpace ℝ D) (he : Orthonormal ℝ e) :
    (∑ r, ‖z r‖ ^ 2) / p ≤
        ‖(WithLp.equiv 2 _).symm (querySym (p := p) (fun r i => e r i) (fun r i => z r i))‖ ^ 2 ∧
      ‖(WithLp.equiv 2 _).symm (querySym (p := p) (fun r i => e r i) (fun r i => z r i))‖ ^ 2 ≤
        ∑ r, ‖z r‖ ^ 2 := by
  have h := d2_orthonormal_energy_bounds hp (fun r i => e r i)
    (fun r i => z r i) (by
      intro r s
      rw [coordInner_eq_euclidean]
      exact orthonormal_iff_ite.mp he r s)
  simpa only [coordInner_eq_euclidean, real_inner_self_eq_norm_sq] using h

/-- The manuscript's diagonal/off-diagonal formula in any orthonormal basis
containing the query family, selected by the embedding ι. -/
theorem d2_basis_coordinate_identity {J : Type*} [Fintype J] [DecidableEq J]
    {p : ℕ} (hp : 3 ≤ p) (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ D))
    (ι : R ↪ J) (z : R → EuclideanSpace ℝ D) :
    ‖(WithLp.equiv 2 _).symm (querySym (p := p)
        (fun r i => b (ι r) i) (fun r i => z r i))‖ ^ 2 =
      (∑ r, (@inner ℝ _ _ (b (ι r)) (z r)) ^ 2) +
      (1 / p : ℝ) * ∑ r, ∑ j, if j = ι r then 0
        else (@inner ℝ _ _ (b j) (z r)) ^ 2 := by
  have he : Orthonormal ℝ (fun r => b (ι r)) := by
    apply orthonormal_iff_ite.mpr
    intro r s
    simpa only [EmbeddingLike.apply_eq_iff_eq] using
      orthonormal_iff_ite.mp b.orthonormal (ι r) (ι s)
  have hparseval (r : R) :
      (∑ j, (@inner ℝ _ _ (b j) (z r)) ^ 2) = ‖z r‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner (z r)
  have hsplit (r : R) : ‖z r‖ ^ 2 =
      (@inner ℝ _ _ (b (ι r)) (z r)) ^ 2 +
      ∑ j, if j = ι r then 0 else (@inner ℝ _ _ (b j) (z r)) ^ 2 := by
    rw [← hparseval r]
    calc
      _ = ∑ j, ((if j = ι r then (@inner ℝ _ _ (b (ι r)) (z r)) ^ 2 else 0) +
          (if j = ι r then 0 else (@inner ℝ _ _ (b j) (z r)) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j = ι r <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [d2_orthonormal_frobenius_identity hp (fun r => b (ι r)) z he]
  have hdiag (r : R) : (@inner ℝ _ _ (z r) (b (ι r))) ^ 2 =
      (@inner ℝ _ _ (b (ι r)) (z r)) ^ 2 := by rw [real_inner_comm]
  simp_rw [hdiag, hsplit, Finset.sum_add_distrib]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  ring

end GeneralDegree

section SourceObservation
variable {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R]

omit [Fintype D] [DecidableEq D] [Fintype R] in
theorem queryInsertion_eval {p : ℕ} (q z : R → D → ℝ)
    (r : R) (k : Fin p) (i : Fin p → D) :
    queryInsertion q z r k i =
      z r (i k) * ∏ a ∈ Finset.univ.erase k, q r (i a) := by
  unfold queryInsertion pureTensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  simp [(Finset.mem_erase.mp ha).1]

/-- The coordinate matrix of the stacked gradient responses, with q=f/√d. -/
noncomputable def sourceResponseMatrix {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (Fin p → D) ℝ :=
  fun rj i => γ i * ∑ k : Fin p,
    (if i k = rj.2 then 1 else 0) * ∏ a ∈ Finset.univ.erase k, q rj.1 (i a)

/-- Adjoint identity for the explicit coordinate matrix, not an assumed operator decomposition. -/
theorem sourceResponse_adjoint {p : ℕ} (hp : 0 < p)
    (q z : R → D → ℝ) (γ : (Fin p → D) → ℝ) (i : Fin p → D) :
    ((sourceResponseMatrix q γ).transpose.mulVec (fun rj => z rj.1 rj.2)) i =
      (p : ℝ) * γ i * querySym q z i := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  unfold Matrix.mulVec dotProduct sourceResponseMatrix
  simp only [Matrix.transpose_apply, Fintype.sum_prod_type]
  have hentry (r : R) :
      (∑ j : D, γ i * (∑ k : Fin p,
        (if i k = j then 1 else 0) * ∏ a ∈ Finset.univ.erase k, q r (i a)) * z r j) =
      γ i * ∑ k : Fin p, queryInsertion q z r k i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [queryInsertion_eval]
    calc
      _ = ∑ j : D, if i k = j then
          γ i * (∏ a ∈ Finset.univ.erase k, q r (i a)) * z r j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : i k = j <;> simp [h]
      _ = _ := by simp; ring
  simp_rw [hentry]
  simp only [querySym, Fintype.sum_prod_type, ← Finset.mul_sum]
  field_simp
  ring

omit [DecidableEq D] in
/-- The Hamiltonian along a specified direction has the gradient coefficient used above. -/
theorem sourceHamiltonian_directional_derivative {p : ℕ}
    (q z : D → ℝ) (γ G : (Fin p → D) → ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin p → D, γ i * G i * ∏ a : Fin p, (q (i a) + t * z (i a)))
      (∑ i : Fin p → D, γ i * G i * ∑ k : Fin p,
        z (i k) * ∏ a ∈ Finset.univ.erase k, q (i a)) 0 := by
  apply HasDerivAt.sum
  intro i hi
  apply HasDerivAt.const_mul
  have h (a : Fin p) : HasDerivAt (fun t : ℝ => q (i a) + t * z (i a)) (z (i a)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z (i a))).const_add (q (i a))
  simpa [mul_comm] using HasDerivAt.finset_prod (u := Finset.univ) (fun a ha => h a)

omit [Fintype R] in
/-- Each matrix row is the corresponding partial derivative of the Hamiltonian. -/
theorem sourceResponse_coordinate_derivative {p : ℕ}
    (q : R → D → ℝ) (γ G : (Fin p → D) → ℝ) (r : R) (j : D) :
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin p → D, γ i * G i * ∏ a : Fin p,
        (q r (i a) + t * (if i a = j then 1 else 0)))
      ((sourceResponseMatrix q γ).mulVec G (r, j)) 0 := by
  simpa [sourceResponseMatrix, Matrix.mulVec, dotProduct, mul_assoc, mul_comm, mul_left_comm]
    using sourceHamiltonian_directional_derivative (q r)
      (fun j' => if j' = j then 1 else 0) γ G

omit [Fintype D] [Fintype R] in
/-- Degree-(p-1) homogeneity gives the finite-dimensional normalization exactly. -/
theorem sourceResponse_scaling {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (δ : ℝ) :
    sourceResponseMatrix (fun r j => δ * q r j) γ =
      δ^(p-1) • sourceResponseMatrix q γ := by
  ext rj i
  unfold sourceResponseMatrix
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

omit [Fintype D] [Fintype R] in
theorem sourceResponse_normalization {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (δ : ℝ) (hδ : δ ≠ 0) :
    (δ^(p-1))⁻¹ • sourceResponseMatrix (fun r j => δ * q r j) γ =
      sourceResponseMatrix q γ := by
  rw [sourceResponse_scaling, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hδ), one_smul]

theorem weighted_coordinate_energy_bounds {T : Type*} [Fintype T]
    (γ x : T → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) :
    γmin^2 * coordInner x x ≤ coordInner (fun i => γ i * x i) (fun i => γ i * x i) ∧
      coordInner (fun i => γ i * x i) (fun i => γ i * x i) ≤ γmax^2 * coordInner x x := by
  unfold coordInner
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i hi
  · have hsq : γmin^2 ≤ (γ i)^2 := by nlinarith [(hγ i).1]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (x i))]
  · have hsq : (γ i)^2 ≤ γmax^2 := by
      have h0 : 0 ≤ γ i := le_trans hmin (hγ i).1
      nlinarith [(hγ i).2]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (x i))]

/-- The deterministic covariance matrix before the Gaussian law is introduced. -/
noncomputable def sourceResponseCovariance {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (R × D) ℝ :=
  sourceResponseMatrix q γ * (sourceResponseMatrix q γ).transpose

theorem sourceResponseCovariance_quadratic {p : ℕ} (q : R → D → ℝ)
    (γ : (Fin p → D) → ℝ) (Z : R × D → ℝ) :
    coordInner Z ((sourceResponseCovariance q γ).mulVec Z) =
      coordInner ((sourceResponseMatrix q γ).transpose.mulVec Z)
        ((sourceResponseMatrix q γ).transpose.mulVec Z) := by
  change dotProduct Z ((sourceResponseMatrix q γ * (sourceResponseMatrix q γ).transpose).mulVec Z) =
    dotProduct ((sourceResponseMatrix q γ).transpose.mulVec Z)
      ((sourceResponseMatrix q γ).transpose.mulVec Z)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- The actual covariance bound for orthonormal normalized queries (a=b=1).
See `GramCoercivity` for the response covariance bounds under the general
query Gram hypotheses of Lemma D.3. -/
theorem sourceResponseCovariance_orthonormal_bounds [DecidableEq R]
    {p : ℕ} (hp : 3 ≤ p) (q z : R → D → ℝ)
    (hq : ∀ r s, coordInner (q r) (q s) = if r = s then 1 else 0)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) :
    (p : ℝ) * γmin^2 * (∑ r, coordInner (z r) (z r)) ≤
        coordInner (fun rj => z rj.1 rj.2)
          ((sourceResponseCovariance q γ).mulVec (fun rj => z rj.1 rj.2)) ∧
      coordInner (fun rj => z rj.1 rj.2)
          ((sourceResponseCovariance q γ).mulVec (fun rj => z rj.1 rj.2)) ≤
        (p : ℝ)^2 * γmax^2 * ∑ r, coordInner (z r) (z r) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hqbound := d2_orthonormal_energy_bounds hp q z hq
  have hw := weighted_coordinate_energy_bounds γ (querySym (p := p) q z)
    γmin γmax hmin hγ
  have hscale :
      coordInner (fun i => (p : ℝ) * γ i * querySym q z i)
        (fun i => (p : ℝ) * γ i * querySym q z i) =
      (p : ℝ)^2 * coordInner (fun i => γ i * querySym q z i)
        (fun i => γ i * querySym q z i) := by
    unfold coordInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [sourceResponseCovariance_quadratic]
  have hadj : (sourceResponseMatrix q γ).transpose.mulVec (fun rj => z rj.1 rj.2) =
      fun i => (p : ℝ) * γ i * querySym q z i := by
    funext i
    exact sourceResponse_adjoint (by omega : 0 < p) q z γ i
  rw [hadj, hscale]
  constructor
  · calc
      _ = (p : ℝ)^2 * (γmin^2 * ((∑ r, coordInner (z r) (z r)) / p)) := by
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hqbound.1 (sq_nonneg γmin)) hw.1)
        (sq_nonneg (p : ℝ))
  · calc
      _ ≤ (p : ℝ)^2 * (γmax^2 * ∑ r, coordInner (z r) (z r)) :=
        mul_le_mul_of_nonneg_left
          (le_trans hw.2 (mul_le_mul_of_nonneg_left hqbound.2 (sq_nonneg γmax)))
          (sq_nonneg (p : ℝ))
      _ = _ := by ring

end SourceObservation

end AmpLean
