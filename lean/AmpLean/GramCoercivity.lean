import AmpLean.SymmetrizedQueries

/-!
Deterministic coercivity under the original query-Gram bounds (Lemma D.3).

The tensor-power estimates apply to arbitrary tensors. Polar factors and the
ambient extension are constructed from the actual query Gram. Transporting D.2
through this extension and the amplitude multiplier gives the two-sided bound.
The final statement uses d⁻¹FᵀF, the finite-system Hamiltonian derivative matrix,
and exactly the manuscript's rho-based constants.

These operator inequalities hold for a fixed query stack. `GaussianModel`
identifies the Gaussian response covariance, and `GaussianSourceHistory`
handles adaptive queries by conditioning on the history.
-/

namespace AmpLean
section TensorPower
variable {D : Type*} [Fintype D]

theorem sum_words_succ {p : ℕ} (f : (Fin (p+1) → D) → ℝ) :
    (∑ i, f i) = ∑ a : D, ∑ j : Fin p → D, f (Fin.cons a j) := by
  simpa [Fintype.sum_prod_type, Fin.consEquiv] using
    (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p+1) => D)) f).symm

/-- The full Kronecker tensor-power action, on arbitrary coordinate tensors. -/
noncomputable def tensorPower (B : Matrix D D ℝ) (p : ℕ)
    (x : (Fin p → D) → ℝ) (i : Fin p → D) : ℝ :=
  ∑ j : Fin p → D, (∏ a, B (i a) (j a)) * x j

theorem tensorPower_zero (B : Matrix D D ℝ) (x : (Fin 0 → D) → ℝ) :
    tensorPower B 0 x = x := by
  funext i
  have hi : i = default := Subsingleton.elim _ _
  simp [tensorPower, hi]

theorem tensorPower_succ (B : Matrix D D ℝ) (p : ℕ)
    (x : (Fin (p+1) → D) → ℝ) (a : D) (i : Fin p → D) :
    tensorPower B (p+1) x (Fin.cons a i) =
      ∑ b : D, B a b * tensorPower B p (fun j => x (Fin.cons b j)) i := by
  unfold tensorPower
  rw [sum_words_succ]
  simp [Fin.prod_univ_succ, Finset.mul_sum, mul_assoc]

theorem tensorPower_pure (B : Matrix D D ℝ) {p : ℕ}
    (v : Fin p → D → ℝ) :
    tensorPower B p (pureTensor v) = pureTensor (fun a => B.mulVec (v a)) := by
  funext i
  unfold tensorPower pureTensor Matrix.mulVec dotProduct
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun a j => B (i a) j * v a j)).symm

theorem tensorPower_sum (B : Matrix D D ℝ) {p : ℕ}
    {A : Type*} [Fintype A] (x : A → (Fin p → D) → ℝ) :
    tensorPower B p (fun i => ∑ a, x a i) = fun i => ∑ a, tensorPower B p (x a) i := by
  funext i
  simp only [tensorPower, Finset.mul_sum]
  exact Finset.sum_comm

theorem tensorPower_div (B : Matrix D D ℝ) {p : ℕ}
    (x : (Fin p → D) → ℝ) (c : ℝ) :
    tensorPower B p (fun i => x i / c) = fun i => tensorPower B p x i / c := by
  funext i
  simp [tensorPower, Finset.sum_div, mul_div_assoc]

theorem tensorPower_querySym (B : Matrix D D ℝ) {p : ℕ}
    {R : Type*} [Fintype R] (e z : R → D → ℝ) :
    tensorPower B p (querySym e z) =
      querySym (fun r => B.mulVec (e r)) (fun r => B.mulVec (z r)) := by
  have hins (r : R) (k : Fin p) : tensorPower B p (queryInsertion e z r k) =
      queryInsertion (fun r => B.mulVec (e r)) (fun r => B.mulVec (z r)) r k := by
    unfold queryInsertion
    rw [tensorPower_pure]
    apply congrArg (fun v : Fin p → D → ℝ => pureTensor v)
    funext a
    by_cases h : a = k <;> simp [h]
  unfold querySym
  rw [tensorPower_div, tensorPower_sum]
  simp_rw [hins]

theorem coordEnergy_words_succ {p : ℕ} (x : (Fin (p+1) → D) → ℝ) :
    coordInner x x = ∑ a : D,
      coordInner (fun j : Fin p → D => x (Fin.cons a j)) (fun j => x (Fin.cons a j)) := by
  exact sum_words_succ (fun i => x i * x i)

/-- Tensorization of squared-norm bounds; no spectral assumption is made on B here. -/
theorem tensorPower_energy_bounds (B : Matrix D D ℝ) (L U : ℝ)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hB : ∀ v : D → ℝ, L * coordInner v v ≤ coordInner (B.mulVec v) (B.mulVec v) ∧
      coordInner (B.mulVec v) (B.mulVec v) ≤ U * coordInner v v) :
    ∀ (p : ℕ) (x : (Fin p → D) → ℝ),
      L^p * coordInner x x ≤ coordInner (tensorPower B p x) (tensorPower B p x) ∧
      coordInner (tensorPower B p x) (tensorPower B p x) ≤ U^p * coordInner x x := by
  intro p
  induction p with
  | zero => intro x; simp [tensorPower_zero]
  | succ p ih =>
    intro x
    let y : D → (Fin p → D) → ℝ := fun a => tensorPower B p (fun j => x (Fin.cons a j))
    have hs : coordInner (tensorPower B (p+1) x) (tensorPower B (p+1) x) =
        ∑ j : Fin p → D, coordInner (B.mulVec (fun a => y a j))
          (B.mulVec (fun a => y a j)) := by
      rw [coordEnergy_words_succ]
      simp only [coordInner, tensorPower_succ, Matrix.mulVec, dotProduct, y]
      exact Finset.sum_comm
    have hy : (∑ j : Fin p → D, coordInner (fun a => y a j) (fun a => y a j)) =
        ∑ a : D, coordInner (y a) (y a) := Finset.sum_comm
    have hm : L * (∑ a : D, coordInner (y a) (y a)) ≤
        coordInner (tensorPower B (p+1) x) (tensorPower B (p+1) x) ∧
        coordInner (tensorPower B (p+1) x) (tensorPower B (p+1) x) ≤
          U * ∑ a : D, coordInner (y a) (y a) := by
      rw [hs, ← hy]
      simp only [Finset.mul_sum]
      constructor <;> apply Finset.sum_le_sum <;> intro j hj
      · exact (hB _).1
      · exact (hB _).2
    have hi : L^p * coordInner x x ≤ ∑ a : D, coordInner (y a) (y a) ∧
        (∑ a : D, coordInner (y a) (y a)) ≤ U^p * coordInner x x := by
      rw [coordEnergy_words_succ]
      simp only [Finset.mul_sum]
      constructor <;> apply Finset.sum_le_sum <;> intro a ha
      · exact (ih _).1
      · exact (ih _).2
    constructor
    · calc
        _ = L * (L^p * coordInner x x) := by rw [pow_succ]; ring
        _ ≤ L * ∑ a : D, coordInner (y a) (y a) := mul_le_mul_of_nonneg_left hi.1 hL
        _ ≤ _ := hm.1
    · calc
        _ ≤ U * ∑ a : D, coordInner (y a) (y a) := hm.2
        _ ≤ U * (U^p * coordInner x x) := mul_le_mul_of_nonneg_left hi.2 hU
        _ = _ := by rw [pow_succ]; ring

end TensorPower
end AmpLean

namespace AmpLean
section GramPolar
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem coordInner_self_pos (v : R → ℝ) (hv : v ≠ 0) : 0 < coordInner v v := by
  have h : 0 < dotProduct (star v) v := Matrix.dotProduct_star_self_pos_iff.mpr hv
  simpa only [coordInner, dotProduct, star_trivial] using h

omit [DecidableEq R] in
theorem gram_posDef_of_lower_bound (Q : Matrix D R ℝ) (a : ℝ) (ha : 0 < a)
    (hQ : ∀ v : R → ℝ, a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v)) :
    (Q.transpose * Q).PosDef := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self Q).isHermitian
  · intro v hv
    have h := lt_of_lt_of_le (mul_pos ha (coordInner_self_pos v hv)) (hQ v)
    simpa only [coordInner, dotProduct, star_trivial] using h

/-- The polar factors are constructed from the query Gram, not supplied as assumptions. -/
theorem gram_polar_factors (Q : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a)
    (hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v) ∧
      coordInner v ((Q.transpose * Q).mulVec v) ≤ b * coordInner v v) :
    ∃ (S : Matrix R R ℝ) (E : Matrix D R ℝ),
      S.PosSemidef ∧ IsUnit S ∧ S * S = Q.transpose * Q ∧
      E.transpose * E = 1 ∧ E * S = Q ∧
      (∀ v : R → ℝ, a * coordInner v v ≤ coordInner (S.mulVec v) (S.mulVec v) ∧
        coordInner (S.mulVec v) (S.mulVec v) ≤ b * coordInner v v) := by
  have hG := gram_posDef_of_lower_bound Q a ha (fun v => (hQ v).1)
  let S := hG.posSemidef.sqrt
  have hS : S.PosSemidef := hG.posSemidef.posSemidef_sqrt
  have hsq : S * S = Q.transpose * Q := hG.posSemidef.sqrt_mul_self
  have hdet : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hprod : S.det * S.det = (Q.transpose * Q).det := by
      rw [← Matrix.det_mul, hsq]
    have hpos := hG.det_pos
    rw [hz, zero_mul] at hprod
    linarith
  have hunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hdet
  have hSt : S.transpose = S := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hInvt : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hleft : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hright : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  let E := Q * S⁻¹
  refine ⟨S, E, hS, hunit, hsq, ?_, ?_, ?_⟩
  · calc
      E.transpose * E = S⁻¹ * (Q.transpose * Q) * S⁻¹ := by
        simp only [E, Matrix.transpose_mul, hInvt, Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hsq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hleft, hright, Matrix.one_mul]
  · simp only [E, Matrix.mul_assoc, hleft, Matrix.mul_one]
  · intro v
    have heq : coordInner v ((Q.transpose * Q).mulVec v) =
        coordInner (S.mulVec v) (S.mulVec v) := by
      have hSS : S.transpose * S = Q.transpose * Q := by rw [hSt, hsq]
      rw [← hSS]
      change dotProduct v ((S.transpose * S).mulVec v) = dotProduct (S.mulVec v) (S.mulVec v)
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa only [heq] using hQ v

end GramPolar
end AmpLean

namespace AmpLean
section PolarExtension
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

/-- Extend an operator on the orthonormal columns of E by the identity on their complement. -/
noncomputable def orthogonalExtension (E : Matrix D R ℝ) (S : Matrix R R ℝ) : Matrix D D ℝ :=
  E * S * E.transpose + (1 - E * E.transpose)

theorem orthogonalExtension_mul (E : Matrix D R ℝ) (hE : E.transpose * E = 1)
    (S T : Matrix R R ℝ) :
    orthogonalExtension E S * orthogonalExtension E T = orthogonalExtension E (S*T) := by
  let F := fun A : Matrix R R ℝ => E * A * E.transpose
  have hF (A B : Matrix R R ℝ) : F A * F B = F (A*B) := by
    dsimp [F]
    calc
      _ = E * A * (E.transpose * E) * B * E.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hP : E * E.transpose = F 1 := by simp [F]
  change (F S + (1-E*E.transpose)) * (F T + (1-E*E.transpose)) = F (S*T) + (1-E*E.transpose)
  rw [hP]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hF]
  abel

omit [Fintype D] in
theorem orthogonalExtension_one (E : Matrix D R ℝ) : orthogonalExtension E 1 = 1 := by
  simp [orthogonalExtension]

theorem orthogonalExtension_on_columns (E : Matrix D R ℝ) (hE : E.transpose * E = 1)
    (S : Matrix R R ℝ) : orthogonalExtension E S * E = E * S := by
  unfold orthogonalExtension
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]
  have h1 : E * S * E.transpose * E = E * S := by
    rw [Matrix.mul_assoc, hE, Matrix.mul_one]
  have h2 : E * E.transpose * E = E := by
    rw [Matrix.mul_assoc, hE, Matrix.mul_one]
  rw [h1, h2, sub_self, add_zero]

theorem orthogonalExtension_inverse (E : Matrix D R ℝ) (hE : E.transpose * E = 1)
    (S : Matrix R R ℝ) (hS : IsUnit S) :
    orthogonalExtension E S * orthogonalExtension E S⁻¹ = 1 ∧
      orthogonalExtension E S⁻¹ * orthogonalExtension E S = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hS
  constructor
  · rw [orthogonalExtension_mul E hE, Matrix.mul_nonsing_inv S hd, orthogonalExtension_one]
  · rw [orthogonalExtension_mul E hE, Matrix.nonsing_inv_mul S hd, orthogonalExtension_one]

omit [DecidableEq D] in
theorem orthonormal_columns_inner (E : Matrix D R ℝ) (hE : E.transpose * E = 1)
    (u v : R → ℝ) : coordInner (E.mulVec u) (E.mulVec v) = coordInner u v := by
  change dotProduct (E.mulVec u) (E.mulVec v) = dotProduct u v
  calc
    _ = dotProduct u (E.transpose.mulVec (E.mulVec v)) := by
      conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = _ := by rw [Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]

omit [DecidableEq D] in
theorem orthonormal_columns_complement_energy (E : Matrix D R ℝ) (hE : E.transpose * E = 1)
    (u : R → ℝ) (w : D → ℝ) (hw : E.transpose.mulVec w = 0) :
    coordInner (E.mulVec u + w) (E.mulVec u + w) = coordInner u u + coordInner w w := by
  have hcross : dotProduct (E.mulVec u) w = 0 := by
    calc
      _ = dotProduct u (E.transpose.mulVec w) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by rw [hw]; simp
  change dotProduct (E.mulVec u + w) (E.mulVec u + w) = dotProduct u u + dotProduct w w
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross, dotProduct_comm w, hcross]
  have hi := orthonormal_columns_inner E hE u u
  change dotProduct (E.mulVec u) (E.mulVec u) = dotProduct u u at hi
  rw [hi]; ring

/-- Bounds for the explicitly constructed ambient extension, for every ambient vector. -/
theorem orthogonalExtension_energy_bounds (E : Matrix D R ℝ) (hE : E.transpose * E = 1)
    (S : Matrix R R ℝ) (a b : ℝ)
    (hS : ∀ u : R → ℝ, a * coordInner u u ≤ coordInner (S.mulVec u) (S.mulVec u) ∧
      coordInner (S.mulVec u) (S.mulVec u) ≤ b * coordInner u u) (v : D → ℝ) :
    min 1 a * coordInner v v ≤
        coordInner ((orthogonalExtension E S).mulVec v) ((orthogonalExtension E S).mulVec v) ∧
      coordInner ((orthogonalExtension E S).mulVec v) ((orthogonalExtension E S).mulVec v) ≤
        max 1 b * coordInner v v := by
  let c := E.transpose.mulVec v
  let w := v - E.mulVec c
  have hw : E.transpose.mulVec w = 0 := by
    change E.transpose.mulVec (v - E.mulVec c) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
    exact sub_self c
  have hv : v = E.mulVec c + w := by dsimp [w]; abel
  have hvE : coordInner v v = coordInner c c + coordInner w w := by
    conv_lhs => rw [hv]
    exact orthonormal_columns_complement_energy E hE c w hw
  have hBv : (orthogonalExtension E S).mulVec v = E.mulVec (S.mulVec c) + w := by
    simp only [orthogonalExtension, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, w, c]
  have hBE : coordInner ((orthogonalExtension E S).mulVec v)
      ((orthogonalExtension E S).mulVec v) = coordInner (S.mulVec c) (S.mulVec c) + coordInner w w := by
    rw [hBv]
    exact orthonormal_columns_complement_energy E hE _ w hw
  have hc : 0 ≤ coordInner c c := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hw0 : 0 ≤ coordInner w w := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hLc := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) a) hc
  have hLw := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) a) hw0
  have hUc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b) hc
  have hUw := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) b) hw0
  rw [hvE, hBE]
  constructor <;> nlinarith [(hS c).1, (hS c).2]

end PolarExtension
end AmpLean

namespace AmpLean
section GramCoercivity
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

theorem gram_ambient_factors (Q : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a)
    (hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v) ∧
      coordInner v ((Q.transpose * Q).mulVec v) ≤ b * coordInner v v) :
    ∃ (B C : Matrix D D ℝ) (E : Matrix D R ℝ),
      E.transpose * E = 1 ∧ B * E = Q ∧ B*C = 1 ∧ C*B = 1 ∧
      (∀ v : D → ℝ, min 1 a * coordInner v v ≤ coordInner (B.mulVec v) (B.mulVec v) ∧
        coordInner (B.mulVec v) (B.mulVec v) ≤ max 1 b * coordInner v v) := by
  obtain ⟨S, E, hS, hu, hsq, hE, hES, hbound⟩ := gram_polar_factors Q a b ha hQ
  obtain ⟨hBC, hCB⟩ := orthogonalExtension_inverse E hE S hu
  refine ⟨orthogonalExtension E S, orthogonalExtension E S⁻¹, E, hE, ?_, hBC, hCB, ?_⟩
  · rw [orthogonalExtension_on_columns E hE, hES]
  · exact orthogonalExtension_energy_bounds E hE S a b hbound

/-- D.2 transported from constructed orthonormal columns to the original Gram-bounded queries. -/
theorem gram_querySym_energy_bounds {p : ℕ} (hp : 3 ≤ p)
    (Q : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a)
    (hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v) ∧
      coordInner v ((Q.transpose * Q).mulVec v) ≤ b * coordInner v v)
    (z : R → D → ℝ) :
    (min 1 a)^p / ((p : ℝ) * max 1 b) * (∑ r, coordInner (z r) (z r)) ≤
        coordInner (querySym (p := p) (fun r i => Q i r) z) (querySym (fun r i => Q i r) z) ∧
      coordInner (querySym (p := p) (fun r i => Q i r) z) (querySym (fun r i => Q i r) z) ≤
        (max 1 b)^p / min 1 a * ∑ r, coordInner (z r) (z r) := by
  obtain ⟨B, C, E, hE, hBE, hBC, hCB, hB⟩ := gram_ambient_factors Q a b ha hQ
  let e : R → D → ℝ := fun r i => E i r
  let y : R → D → ℝ := fun r => C.mulVec (z r)
  have hL : 0 < min (1 : ℝ) a := lt_min (by norm_num) ha
  have hU : 0 < max (1 : ℝ) b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hBy (r : R) : B.mulVec (y r) = z r := by
    simp only [y, Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]
  have hBe (r : R) : B.mulVec (e r) = fun i => Q i r := by
    funext i
    exact congrFun (congrFun hBE i) r
  have he : ∀ r s, coordInner (e r) (e s) = if r = s then 1 else 0 := by
    intro r s
    have h := congrFun (congrFun hE r) s
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, coordInner, e] using h
  have hnatural : tensorPower B p (querySym e y) = querySym (fun r i => Q i r) z := by
    rw [tensorPower_querySym]
    simp_rw [hBy, hBe]
  have hTensor := tensorPower_energy_bounds B (min 1 a) (max 1 b) hL.le hU.le hB p (querySym e y)
  rw [hnatural] at hTensor
  have hD2 := d2_orthonormal_energy_bounds hp e y he
  have hY : min 1 a * (∑ r, coordInner (y r) (y r)) ≤ ∑ r, coordInner (z r) (z r) ∧
      (∑ r, coordInner (z r) (z r)) ≤ max 1 b * ∑ r, coordInner (y r) (y r) := by
    simp only [Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro r hr
    · simpa only [hBy] using (hB (y r)).1
    · simpa only [hBy] using (hB (y r)).2
  have hlo : (∑ r, coordInner (z r) (z r)) / max 1 b ≤ ∑ r, coordInner (y r) (y r) :=
    (div_le_iff₀ hU).mpr (by nlinarith [hY.2])
  have hhi : (∑ r, coordInner (y r) (y r)) ≤ (∑ r, coordInner (z r) (z r)) / min 1 a :=
    (le_div_iff₀ hL).mpr (by nlinarith [hY.1])
  constructor
  · calc
      _ = (min 1 a)^p * (((∑ r, coordInner (z r) (z r)) / max 1 b) / p) := by ring
      _ ≤ (min 1 a)^p * ((∑ r, coordInner (y r) (y r)) / p) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlo hpR.le) (pow_nonneg hL.le _)
      _ ≤ (min 1 a)^p * coordInner (querySym e y) (querySym e y) :=
        mul_le_mul_of_nonneg_left hD2.1 (pow_nonneg hL.le _)
      _ ≤ _ := hTensor.1
  · calc
      _ ≤ (max 1 b)^p * coordInner (querySym e y) (querySym e y) := hTensor.2
      _ ≤ (max 1 b)^p * ∑ r, coordInner (y r) (y r) :=
        mul_le_mul_of_nonneg_left hD2.2 (pow_nonneg hU.le _)
      _ ≤ (max 1 b)^p * ((∑ r, coordInner (z r) (z r)) / min 1 a) :=
        mul_le_mul_of_nonneg_left hhi (pow_nonneg hU.le _)
      _ = _ := by ring

/-- The actual source-response covariance bound under the original Gram conditions. -/
theorem sourceResponseCovariance_gram_bounds {p : ℕ} (hp : 3 ≤ p)
    (Q : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a)
    (hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v) ∧
      coordInner v ((Q.transpose * Q).mulVec v) ≤ b * coordInner v v)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) (z : R → D → ℝ) :
    ((p : ℝ) * γmin^2 * (min 1 a)^p / max 1 b) * (∑ r, coordInner (z r) (z r)) ≤
        coordInner (fun rj => z rj.1 rj.2)
          ((sourceResponseCovariance (fun r i => Q i r) γ).mulVec (fun rj => z rj.1 rj.2)) ∧
      coordInner (fun rj => z rj.1 rj.2)
          ((sourceResponseCovariance (fun r i => Q i r) γ).mulVec (fun rj => z rj.1 rj.2)) ≤
        ((p : ℝ)^2 * γmax^2 * (max 1 b)^p / min 1 a) * ∑ r, coordInner (z r) (z r) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hqbound := gram_querySym_energy_bounds hp Q a b ha hQ z
  have hw := weighted_coordinate_energy_bounds γ (querySym (p := p) (fun r i => Q i r) z)
    γmin γmax hmin hγ
  have hadj : (sourceResponseMatrix (fun r i => Q i r) γ).transpose.mulVec (fun rj => z rj.1 rj.2) =
      fun i => (p : ℝ) * γ i * querySym (fun r i => Q i r) z i := by
    funext i
    exact sourceResponse_adjoint (by omega : 0 < p) _ z γ i
  have hscale : coordInner
      (fun i => (p : ℝ) * γ i * querySym (fun r i => Q i r) z i)
      (fun i => (p : ℝ) * γ i * querySym (fun r i => Q i r) z i) =
      (p : ℝ)^2 * coordInner (fun i => γ i * querySym (fun r i => Q i r) z i)
        (fun i => γ i * querySym (fun r i => Q i r) z i) := by
    unfold coordInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [sourceResponseCovariance_quadratic, hadj, hscale]
  constructor
  · calc
      _ = (p : ℝ)^2 * (γmin^2 * ((min 1 a)^p / ((p : ℝ) * max 1 b) *
          (∑ r, coordInner (z r) (z r)))) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hqbound.1 (sq_nonneg γmin)) hw.1)
        (sq_nonneg (p : ℝ))
  · calc
      _ ≤ (p : ℝ)^2 * (γmax^2 * ((max 1 b)^p / min 1 a * ∑ r, coordInner (z r) (z r))) :=
        mul_le_mul_of_nonneg_left
          (le_trans hw.2 (mul_le_mul_of_nonneg_left hqbound.2 (sq_nonneg γmax)))
          (sq_nonneg (p : ℝ))
      _ = _ := by ring

theorem min_sqrt_square (a : ℝ) (ha : 0 ≤ a) : min 1 a = (min 1 (Real.sqrt a))^2 := by
  have hs := Real.sq_sqrt ha
  have hs0 := Real.sqrt_nonneg a
  by_cases h : a ≤ 1
  · have ht : Real.sqrt a ≤ 1 := by nlinarith
    rw [min_eq_right h, min_eq_right ht, hs]
  · have ht : 1 ≤ Real.sqrt a := by nlinarith
    rw [min_eq_left (le_of_not_ge h), min_eq_left ht]
    norm_num

theorem max_sqrt_square (b : ℝ) (hb : 0 ≤ b) : max 1 b = (max 1 (Real.sqrt b))^2 := by
  have hs := Real.sq_sqrt hb
  have hs0 := Real.sqrt_nonneg b
  by_cases h : b ≤ 1
  · have ht : Real.sqrt b ≤ 1 := by nlinarith
    rw [max_eq_left h, max_eq_left ht]
    norm_num
  · have ht : 1 ≤ Real.sqrt b := by nlinarith
    rw [max_eq_right (le_of_not_ge h), max_eq_right ht, hs]

/-- The two-sided D.3 bound with exactly the rho-based constants in the manuscript. -/
theorem sourceResponseCovariance_d3_bounds {p : ℕ} (hp : 3 ≤ p)
    (Q : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v) ∧
      coordInner v ((Q.transpose * Q).mulVec v) ≤ b * coordInner v v)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) (z : R → D → ℝ) :
    ((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) / (max 1 (Real.sqrt b))^2) *
        (∑ r, coordInner (z r) (z r)) ≤
        coordInner (fun rj => z rj.1 rj.2)
          ((sourceResponseCovariance (fun r i => Q i r) γ).mulVec (fun rj => z rj.1 rj.2)) ∧
      coordInner (fun rj => z rj.1 rj.2)
          ((sourceResponseCovariance (fun r i => Q i r) γ).mulVec (fun rj => z rj.1 rj.2)) ≤
        ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2) *
          ∑ r, coordInner (z r) (z r) := by
  simpa only [min_sqrt_square a ha.le, max_sqrt_square b (le_trans ha.le hab), ← pow_mul]
    using sourceResponseCovariance_gram_bounds hp Q a b ha hQ γ γmin γmax hmin hγ z

/-- The original Loewner hypotheses imply the actual covariance Loewner bounds. -/
theorem sourceResponseCovariance_d3_operator_bounds {p : ℕ} (hp : 3 ≤ p)
    (Q : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hQL : (Q.transpose * Q - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hQU : (b • (1 : Matrix R R ℝ) - Q.transpose * Q).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) :
    (sourceResponseCovariance (fun r i => Q i r) γ -
        ((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) / (max 1 (Real.sqrt b))^2) • 1).PosSemidef ∧
      (((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2) • 1 -
        sourceResponseCovariance (fun r i => Q i r) γ).PosSemidef := by
  have hQ (v : R → ℝ) :
      a * coordInner v v ≤ coordInner v ((Q.transpose * Q).mulVec v) ∧
      coordInner v ((Q.transpose * Q).mulVec v) ≤ b * coordInner v v := by
    have hL := hQL.2 v
    have hU := hQU.2 v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul] at hL hU
    exact ⟨sub_nonneg.mp hL, sub_nonneg.mp hU⟩
  have hM : (sourceResponseCovariance (fun r i => Q i r) γ).IsHermitian := by
    simpa only [sourceResponseCovariance, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (Matrix.posSemidef_self_mul_conjTranspose (sourceResponseMatrix (fun r i => Q i r) γ)).isHermitian
  have hc (c : ℝ) : (c • (1 : Matrix (R × D) (R × D) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  constructor
  · refine ⟨hM.sub (hc _), ?_⟩
    intro Z
    have h := (sourceResponseCovariance_d3_bounds hp Q a b ha hab hQ γ γmin γmax hmin.le hγ
      (fun r i => Z (r,i))).1
    have hh : 0 ≤ coordInner Z ((sourceResponseCovariance (fun r i => Q i r) γ).mulVec Z) -
        ((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) / (max 1 (Real.sqrt b))^2) * coordInner Z Z := by
      apply sub_nonneg.mpr
      simpa only [coordInner, Fintype.sum_prod_type] using h
    simpa only [coordInner, dotProduct, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm] using hh
  · refine ⟨(hc _).sub hM, ?_⟩
    intro Z
    have h := (sourceResponseCovariance_d3_bounds hp Q a b ha hab hQ γ γmin γmax hmin.le hγ
      (fun r i => Z (r,i))).2
    have hh : 0 ≤ ((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2) *
        coordInner Z Z - coordInner Z ((sourceResponseCovariance (fun r i => Q i r) γ).mulVec Z) := by
      apply sub_nonneg.mpr
      simpa only [coordInner, Fintype.sum_prod_type] using h
    simpa only [coordInner, dotProduct, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm] using hh

end GramCoercivity
end AmpLean

namespace AmpLean

/-- The square-root normalization is the d^{-(p-1)/2} factor used in the Hamiltonian. -/
theorem source_normalization_factor {p : ℕ} (hp : 1 ≤ p) (d : ℝ) (hd : 0 ≤ d) :
    ((Real.sqrt d)^(p-1))⁻¹ = Real.rpow d (-((p : ℝ)-1)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd, ← Real.rpow_neg hd]
  congr 1
  rw [Nat.cast_sub hp]
  norm_num
  ring

end AmpLean

namespace AmpLean
section FiniteCoercivity
variable {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

/-- Normalized query columns Q=F/√d, with d the actual ambient coordinate count. -/
noncomputable def normalizedQueryMatrix (F : Matrix D R ℝ) : Matrix D R ℝ :=
  (Real.sqrt (Fintype.card D : ℝ))⁻¹ • F

noncomputable def finiteSourceResponseMatrix {p : ℕ} (F : Matrix D R ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (Fin p → D) ℝ :=
  ((Real.sqrt (Fintype.card D : ℝ))^(p-1))⁻¹ • sourceResponseMatrix (fun r i => F i r) γ

theorem normalizedQueryMatrix_gram (F : Matrix D R ℝ) :
    (normalizedQueryMatrix F).transpose * normalizedQueryMatrix F =
      (Fintype.card D : ℝ)⁻¹ • (F.transpose * F) := by
  have hs : (Real.sqrt (Fintype.card D : ℝ))^2 = Fintype.card D :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [normalizedQueryMatrix, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← mul_inv, ← pow_two, inv_pow, hs]

omit [Fintype R] [DecidableEq R] in
theorem finiteSourceResponse_normalized {p : ℕ} (F : Matrix D R ℝ)
    (γ : (Fin p → D) → ℝ) :
    finiteSourceResponseMatrix F γ =
      sourceResponseMatrix (fun r i => normalizedQueryMatrix F i r) γ := by
  symm
  change sourceResponseMatrix (fun r i => (Real.sqrt (Fintype.card D : ℝ))⁻¹ * F i r) γ = _
  rw [sourceResponse_scaling]
  simp only [inv_pow, finiteSourceResponseMatrix]

omit [Fintype R] [DecidableEq R] in
/-- The finite-system response matrix is the derivative of the normalized Hamiltonian. -/
theorem finiteSourceResponse_coordinate_derivative {p : ℕ}
    (F : Matrix D R ℝ) (γ G : (Fin p → D) → ℝ) (r : R) (j : D) :
    HasDerivAt
      (fun t : ℝ => ((Real.sqrt (Fintype.card D : ℝ))^(p-1))⁻¹ *
        (∑ i : Fin p → D, γ i * G i * ∏ k : Fin p, (F (i k) r + t * (if i k = j then 1 else 0))))
      ((finiteSourceResponseMatrix F γ).mulVec G (r,j)) 0 := by
  simpa only [finiteSourceResponseMatrix, Matrix.smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul] using
    (sourceResponse_coordinate_derivative (fun r i => F i r) γ G r j).const_mul
      (((Real.sqrt (Fintype.card D : ℝ))^(p-1))⁻¹)

omit [Fintype R] [DecidableEq R] in
theorem finiteSourceResponse_coordinate_derivative_rpow {p : ℕ} (hp : 1 ≤ p)
    (F : Matrix D R ℝ) (γ G : (Fin p → D) → ℝ) (r : R) (j : D) :
    HasDerivAt
      (fun t : ℝ => Real.rpow (Fintype.card D : ℝ) (-((p : ℝ)-1)/2) *
        (∑ i : Fin p → D, γ i * G i * ∏ k : Fin p, (F (i k) r + t * (if i k = j then 1 else 0))))
      ((finiteSourceResponseMatrix F γ).mulVec G (r,j)) 0 := by
  simpa only [source_normalization_factor hp _ (Nat.cast_nonneg _)] using
    finiteSourceResponse_coordinate_derivative F γ G r j

noncomputable def finiteSourceResponseCovariance {p : ℕ} (F : Matrix D R ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (R × D) ℝ :=
  finiteSourceResponseMatrix F γ * (finiteSourceResponseMatrix F γ).transpose

/-- D.3 with d⁻¹FᵀF assumptions, the finite-size gradient matrix, and the exact manuscript constants. -/
theorem finiteSourceResponseCovariance_d3_operator_bounds [Nonempty D]
    {p : ℕ} (hp : 3 ≤ p) (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) :
    (finiteSourceResponseCovariance F γ -
        ((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) / (max 1 (Real.sqrt b))^2) • 1).PosSemidef ∧
      (((p : ℝ)^2 * γmax^2 * (max 1 (Real.sqrt b))^(2*p) / (min 1 (Real.sqrt a))^2) • 1 -
        finiteSourceResponseCovariance F γ).PosSemidef := by
  have hQL : ((normalizedQueryMatrix F).transpose * normalizedQueryMatrix F -
      a • (1 : Matrix R R ℝ)).PosSemidef := by rw [normalizedQueryMatrix_gram]; exact hFL
  have hQU : (b • (1 : Matrix R R ℝ) -
      (normalizedQueryMatrix F).transpose * normalizedQueryMatrix F).PosSemidef := by
    rw [normalizedQueryMatrix_gram]; exact hFU
  simpa only [finiteSourceResponseCovariance, finiteSourceResponse_normalized, sourceResponseCovariance]
    using sourceResponseCovariance_d3_operator_bounds hp (normalizedQueryMatrix F)
      a b ha hab hQL hQU γ γmin γmax hmin hγ

end FiniteCoercivity
end AmpLean
