import AmpLean.QueryGramPowers
import AmpLean.SourceCovarianceSplit

/-! Sharp bounds for the equal-slot diagonal part of the actual source covariance.
The original query-Gram bounds suffice; no bound on the complete response
covariance is used to infer a bound on its diagonal part. -/

namespace AmpLean
section SourceDiagonalBounds
variable {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem sourceDiagonalCovariance_unit_mulVec {p : ℕ} (q : R → D → ℝ)
    (z : R × D → ℝ) (r : R) (i : D) :
    (sourceDiagonalCovariance (p := p) q (fun _ => 1)).mulVec z (r,i) =
      (p : ℝ) * (queryGramPower q (p-1)).mulVec (fun s => z (s,i)) r := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sourceDiagonalCovariance_unit_apply,
    queryGramPower, Finset.mul_sum, mul_assoc]

theorem sourceDiagonalCovariance_unit_quadratic {p : ℕ} (q : R → D → ℝ)
    (z : R × D → ℝ) :
    coordInner z ((sourceDiagonalCovariance (p := p) q (fun _ => 1)).mulVec z) =
      (p : ℝ) * ∑ i : D, coordInner (fun r => z (r,i))
        ((queryGramPower q (p-1)).mulVec (fun r => z (r,i))) := by
  simp only [coordInner, Fintype.sum_prod_type, sourceDiagonalCovariance_unit_mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem sourceDiagonalCovariance_gram_bounds {p : ℕ} (hp : 2 ≤ p)
    (q : R → D → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((queryGramPower q 1).mulVec v) ∧
      coordInner v ((queryGramPower q 1).mulVec v) ≤ b * coordInner v v)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) (z : R × D → ℝ) :
    ((p : ℝ) * γmin^2 * a^(p-1)) * coordInner z z ≤
      coordInner z ((sourceDiagonalCovariance q γ).mulVec z) ∧
    coordInner z ((sourceDiagonalCovariance q γ).mulVec z) ≤
      ((p : ℝ) * γmax^2 * b^(p-1)) * coordInner z z := by
  have hsum : (∑ i : D, coordInner (fun r => z (r,i)) (fun r => z (r,i))) =
      coordInner z z := by
    simp only [coordInner, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hpower := queryGramPower_bounds q a b ha hb hQ (p-1) (by omega)
  have hunweighted : ((p : ℝ) * a^(p-1)) * coordInner z z ≤
      coordInner z ((sourceDiagonalCovariance (p := p) q (fun _ => 1)).mulVec z) ∧
      coordInner z ((sourceDiagonalCovariance (p := p) q (fun _ => 1)).mulVec z) ≤
      ((p : ℝ) * b^(p-1)) * coordInner z z := by
    rw [sourceDiagonalCovariance_unit_quadratic, ← hsum]
    simp only [mul_assoc]
    constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact (hpower _).1
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact (hpower _).2
  have hamp := sourceDiagonalCovariance_amplitude_bounds q γ γmin γmax hmin hγ z
  constructor
  · calc
      _ = γmin^2 * (((p : ℝ) * a^(p-1)) * coordInner z z) := by ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left hunweighted.1 (sq_nonneg γmin)) hamp.1
  · calc
      _ ≤ _ := le_trans hamp.2 (mul_le_mul_of_nonneg_left hunweighted.2 (sq_nonneg γmax))
      _ = _ := by ring

/-- The diagonal part of the finite-system, correctly normalized covariance. -/
noncomputable def finiteSourceDiagonalCovariance {p : ℕ} (F : Matrix D R ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (R × D) (R × D) ℝ :=
  sourceDiagonalCovariance (fun r i => normalizedQueryMatrix F i r) γ

omit [DecidableEq R] in
theorem finiteSourceResponseCovariance_split {p : ℕ} (F : Matrix D R ℝ)
    (γ : (Fin p → D) → ℝ) :
    finiteSourceResponseCovariance F γ = finiteSourceDiagonalCovariance F γ +
      sourceCrossCovariance (fun r i => normalizedQueryMatrix F i r) γ := by
  simpa only [finiteSourceResponseCovariance, finiteSourceResponse_normalized,
    sourceResponseCovariance, finiteSourceDiagonalCovariance] using
    sourceResponseCovariance_split (fun r i => normalizedQueryMatrix F i r) γ

/-- The manuscript's dimension-independent diagonal response-Gram constants,
under its original normalized query-Gram Loewner assumptions. -/
theorem finiteSourceDiagonalCovariance_operator_bounds {p : ℕ} (hp : 2 ≤ p)
    (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    (finiteSourceDiagonalCovariance F γ - ((p : ℝ) * γmin^2 * a^(p-1)) • 1).PosSemidef ∧
      (((p : ℝ) * γmax^2 * b^(p-1)) • 1 - finiteSourceDiagonalCovariance F γ).PosSemidef := by
  let q : R → D → ℝ := fun r i => normalizedQueryMatrix F i r
  have hg : queryGramPower q 1 = (Fintype.card D : ℝ)⁻¹ • (F.transpose * F) := by
    rw [← normalizedQueryMatrix_gram]
    ext r s
    simp [queryGramPower, coordInner, Matrix.mul_apply, q]
  have hQ : ∀ v : R → ℝ,
      a * coordInner v v ≤ coordInner v ((queryGramPower q 1).mulVec v) ∧
      coordInner v ((queryGramPower q 1).mulVec v) ≤ b * coordInner v v := by
    intro v
    have hL := hFL.2 v
    have hU := hFU.2 v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul] at hL hU
    rw [hg]
    simpa only [coordInner, dotProduct, Matrix.smul_mulVec_assoc, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_left_comm] using
      And.intro (sub_nonneg.mp hL) (sub_nonneg.mp hU)
  have hM : (finiteSourceDiagonalCovariance F γ).IsHermitian :=
    (sourceDiagonalCovariance_posSemidef q γ).isHermitian
  have hc (c : ℝ) : (c • (1 : Matrix (R × D) (R × D) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  constructor
  · refine ⟨hM.sub (hc _), ?_⟩
    intro z
    have h := sub_nonneg.mpr (sourceDiagonalCovariance_gram_bounds hp q a b ha hb
      hQ γ γmin γmax hmin hγ z).1
    simpa only [finiteSourceDiagonalCovariance, q, coordInner, dotProduct, star_trivial,
      Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm] using h
  · refine ⟨(hc _).sub hM, ?_⟩
    intro z
    have h := sub_nonneg.mpr (sourceDiagonalCovariance_gram_bounds hp q a b ha hb
      hQ γ γmin γmax hmin hγ z).2
    simpa only [finiteSourceDiagonalCovariance, q, coordInner, dotProduct, star_trivial,
      Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm] using h

end SourceDiagonalBounds
end AmpLean
