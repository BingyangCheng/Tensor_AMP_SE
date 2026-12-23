import AmpLean.GaussianTensorNorm
import AmpLean.GaussianSourceHistory

/-! The injective norm controls the actual source gradient uniformly on
Euclidean query balls. Queries in these deterministic statements may be
chosen after observing the entire tensor. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

noncomputable def sourceTensorGradient {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (q : EuclideanSpace ℝ D) (γ G : (Fin p → D) → ℝ) : EuclideanSpace ℝ D :=
  (WithLp.equiv 2 (D → ℝ)).symm
    (fun j => (sourceResponseMatrix (fun _ : Unit => fun i => q i) γ).mulVec G ((), j))

theorem sourceTensorGradient_inner {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (q z : EuclideanSpace ℝ D) (γ G : (Fin p → D) → ℝ) :
    @inner ℝ _ _ z (sourceTensorGradient q γ G) =
      ∑ k : Fin p, orderedTensorForm (fun w => γ w * G w) (Function.update (fun _ => q) k z) := by
  classical
  let A := sourceResponseMatrix (fun _ : Unit => fun i => q i) γ
  have hdot : @inner ℝ _ _ z (sourceTensorGradient q γ G) =
      ∑ w : Fin p → D, (A.transpose.mulVec (fun rj => z rj.2)) w * G w := by
    have h := Matrix.dotProduct_mulVec (fun rj : Unit × D => z rj.2) A G
    rw [← Matrix.mulVec_transpose] at h
    simpa [dotProduct, Fintype.sum_prod_type, sourceTensorGradient, A,
      PiLp.inner_apply, mul_comm] using h
  have hi (w : Fin p → D) : (A.transpose.mulVec (fun rj => z rj.2)) w =
      γ w * ∑ k : Fin p, ∏ j : Fin p, (Function.update (fun _ => q) k z j) (w j) := by
    rw [show A = sourceResponseMatrix (fun _ : Unit => fun i => q i) γ from rfl,
      sourceResponse_adjoint hp (fun _ : Unit => fun i => q i) (fun _ : Unit => fun i => z i)]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [querySym, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
      queryInsertion, pureTensor]
    have hu (k : Fin p) : (∏ j : Fin p, (if j = k then (fun i => z i) else (fun i => q i)) (w j)) =
        ∏ j : Fin p, (Function.update (fun _ => q) k z j) (w j) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : j = k <;> simp [h]
    simp_rw [hu]
    field_simp
    ring
  rw [hdot]
  simp_rw [hi, orderedTensorForm_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem sourceTensorGradient_norm_le {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (q : EuclideanSpace ℝ D) (γ G : (Fin p → D) → ℝ) :
    ‖sourceTensorGradient q γ G‖ ≤ (p : ℝ) *
      ‖orderedTensorForm (fun w => γ w * G w)‖ * ‖q‖^(p - 1) := by
  classical
  let y := sourceTensorGradient q γ G
  have hb (k : Fin p) : ‖orderedTensorForm (fun w => γ w * G w)
      (Function.update (fun _ => q) k y)‖ ≤
        ‖orderedTensorForm (fun w => γ w * G w)‖ * (‖y‖ * ‖q‖^(p - 1)) := by
    convert (orderedTensorForm (fun w => γ w * G w)).le_opNorm
      (Function.update (fun _ => q) k y) using 1
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖Function.update (fun _ => q) k y j‖)
      (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1
    symm
    calc
      _ = ∏ _j ∈ Finset.univ.erase k, ‖q‖ := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1]
      _ = _ := by simp
  have h : ‖y‖^2 ≤ (p : ℝ) * ‖orderedTensorForm (fun w => γ w * G w)‖ * (‖y‖ * ‖q‖^(p - 1)) := by
    calc
      _ = ‖@inner ℝ _ _ y y‖ := by rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ‖∑ k : Fin p, orderedTensorForm (fun w => γ w * G w)
          (Function.update (fun _ => q) k y)‖ := by rw [sourceTensorGradient_inner hp]
      _ ≤ ∑ k : Fin p, ‖orderedTensorForm (fun w => γ w * G w)
          (Function.update (fun _ => q) k y)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin p, ‖orderedTensorForm (fun w => γ w * G w)‖ * (‖y‖ * ‖q‖^(p - 1)) :=
        Finset.sum_le_sum (fun k _ => hb k)
      _ = _ := by simp; ring
  by_cases hy : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [hy]
    positivity
  · have hypos := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    change ‖y‖ ≤ _
    nlinarith

/-- The source gradient uses the actual sqrt(d)-normalized query, with no
change to the original finite response matrix. -/
theorem finite_source_field_gradient {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (f : D → ℝ) (γ G : (Fin p → D) → ℝ) :
    (WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery f γ).mulVec G) =
      sourceTensorGradient
        ((Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f) γ G := by
  unfold finiteSingleSourceQuery sourceTensorGradient
  simp_rw [finiteSourceResponse_normalized]
  rfl

theorem finite_source_field_norm_le {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (f : D → ℝ) (γ G : (Fin p → D) → ℝ) :
    ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery f γ).mulVec G)‖ ≤
      (p : ℝ) * ‖orderedTensorForm (fun w => γ w * G w)‖ *
        ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f‖^(p - 1) := by
  rw [finite_source_field_gradient]
  exact sourceTensorGradient_norm_le hp _ γ G

/-- Uniform growth on a normalized Euclidean ball. It is a pointwise
inequality, so no independence of f and G is required. -/
theorem finite_source_field_uniform_bound {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (f : D → ℝ) (γ G : (Fin p → D) → ℝ)
    (R L : ℝ) (hL : 0 ≤ L)
    (hf : ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => γ w * G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ)) :
    ‖(WithLp.equiv 2 (D → ℝ)).symm ((finiteSingleSourceQuery f γ).mulVec G)‖ ≤
      ((p : ℝ) * L * R^(p - 1)) * Real.sqrt (Fintype.card D : ℝ) := by
  calc
    _ ≤ (p : ℝ) * ‖orderedTensorForm (fun w => γ w * G w)‖ *
        ‖(Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f‖^(p - 1) :=
      finite_source_field_norm_le hp f γ G
    _ ≤ (p : ℝ) * (L * Real.sqrt (Fintype.card D : ℝ)) * R^(p - 1) := by gcongr
    _ = _ := by ring

end AmpLean
