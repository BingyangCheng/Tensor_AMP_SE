import AmpLean.SourceTensorFieldBound

/-! Deterministic stability of the actual ordered-tensor source contraction.
All bounds are simultaneous over the query ball and involve only tensor
injective norms, never an inverse query Gram or a covariance lower bound. -/

namespace AmpLean

theorem sourceTensorGradient_sub_norm_le
    {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (q q' : EuclideanSpace ℝ D) (γ G : (Fin p → D) → ℝ)
    (R : ℝ) (hq : ‖q‖ ≤ R) (hq' : ‖q'‖ ≤ R) :
    ‖sourceTensorGradient q γ G - sourceTensorGradient q' γ G‖ ≤
      (p : ℝ)^2 * ‖orderedTensorForm (fun w => γ w * G w)‖ *
        (max R 1)^(p-1) * ‖q-q'‖ := by
  classical
  let y := sourceTensorGradient q γ G - sourceTensorGradient q' γ G
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy, norm_zero]
    positivity
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let z : EuclideanSpace ℝ D := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), hyn]
  have hzy : @inner ℝ _ _ z y = ‖y‖ := by
    rw [show z = ‖y‖⁻¹ • y from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  let T := orderedTensorForm (fun w => γ w * G w)
  have htuple (u : EuclideanSpace ℝ D) (hu : ‖u‖ ≤ R) (k : Fin p) :
      ‖Function.update (fun _ : Fin p => u) k z‖ ≤ max R 1 := by
    apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right R 1))).mpr
    intro j
    by_cases hj : j = k
    · subst j
      rw [Function.update_self, hz]
      exact le_max_right R 1
    · simpa [hj] using hu.trans (le_max_left R 1)
  have hdiff (k : Fin p) :
      ‖Function.update (fun _ : Fin p => q) k z -
        Function.update (fun _ : Fin p => q') k z‖ ≤ ‖q-q'‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    by_cases hj : j = k <;> simp [hj]
  have hslot (k : Fin p) :
      ‖T (Function.update (fun _ => q) k z) -
        T (Function.update (fun _ => q') k z)‖ ≤
        ‖T‖ * p * (max R 1)^(p-1) * ‖q-q'‖ := by
    have h := T.norm_image_sub_le
      (Function.update (fun _ => q) k z) (Function.update (fun _ => q') k z)
    simp only [Fintype.card_fin] at h
    apply h.trans
    gcongr ‖T‖ * p * ?_ ^ (p-1) * ?_
    · exact max_le (htuple q hq k) (htuple q' hq' k)
    · exact hdiff k
  change ‖y‖ ≤ _
  calc
    ‖y‖ = ‖@inner ℝ _ _ z y‖ := by rw [hzy, norm_norm]
    _ = ‖∑ k : Fin p, (T (Function.update (fun _ => q) k z) -
        T (Function.update (fun _ => q') k z))‖ := by
      rw [show y = sourceTensorGradient q γ G - sourceTensorGradient q' γ G from rfl,
        inner_sub_right, sourceTensorGradient_inner hp, sourceTensorGradient_inner hp,
        ← Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin p, ‖T (Function.update (fun _ => q) k z) -
        T (Function.update (fun _ => q') k z)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin p, ‖T‖ * p * (max R 1)^(p-1) * ‖q-q'‖ :=
      Finset.sum_le_sum (fun k _ => hslot k)
    _ = _ := by simp [T]; ring

theorem sourceTensorGradient_amplitude_sub
    {D : Type*} [Fintype D] [DecidableEq D] {p : ℕ}
    (hp : 0 < p) (q : EuclideanSpace ℝ D) (γ γ' G : (Fin p → D) → ℝ) :
    sourceTensorGradient q γ G - sourceTensorGradient q γ' G =
      sourceTensorGradient q (fun w => γ w - γ' w) G := by
  apply ext_inner_left ℝ
  intro z
  rw [inner_sub_right, sourceTensorGradient_inner hp,
    sourceTensorGradient_inner hp, sourceTensorGradient_inner hp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [orderedTensorForm_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  ring

/-- The sqrt(d) scaling used by the finite source recursion. -/
noncomputable def sourceNormalizedVector {D : Type*} [Fintype D] (f : D → ℝ) :
    EuclideanSpace ℝ D :=
  (Real.sqrt (Fintype.card D : ℝ))⁻¹ • (WithLp.equiv 2 (D → ℝ)).symm f

theorem sourceNormalizedVector_sub {D : Type*} [Fintype D] (f g : D → ℝ) :
    sourceNormalizedVector (f-g) = sourceNormalizedVector f - sourceNormalizedVector g := by
  ext i
  simp [sourceNormalizedVector, mul_sub]

theorem sourceNormalizedVector_add {D : Type*} [Fintype D] (f g : D → ℝ) :
    sourceNormalizedVector (f+g) = sourceNormalizedVector f + sourceNormalizedVector g := by
  ext i
  simp [sourceNormalizedVector, mul_add]

theorem finite_source_field_lipschitz
    {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {p : ℕ}
    (hp : 0 < p) (f g : D → ℝ) (γ G : (Fin p → D) → ℝ)
    (R L : ℝ)
    (hf : ‖sourceNormalizedVector f‖ ≤ R) (hg : ‖sourceNormalizedVector g‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => γ w * G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ)) :
    ‖sourceNormalizedVector
        ((finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery g γ).mulVec G)‖ ≤
      ((p : ℝ)^2 * L * (max R 1)^(p-1)) * ‖sourceNormalizedVector (f-g)‖ := by
  have hd : 0 < Real.sqrt (Fintype.card D : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos
  have he : sourceNormalizedVector
      ((finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery g γ).mulVec G) =
      (Real.sqrt (Fintype.card D : ℝ))⁻¹ •
        (sourceTensorGradient (sourceNormalizedVector f) γ G -
          sourceTensorGradient (sourceNormalizedVector g) γ G) := by
    rw [sourceNormalizedVector_sub, smul_sub]
    congr 1 <;> exact congrArg (fun v => (Real.sqrt (Fintype.card D : ℝ))⁻¹ • v)
      (finite_source_field_gradient _ γ G)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), sourceNormalizedVector_sub]
  calc
    _ ≤ (Real.sqrt (Fintype.card D : ℝ))⁻¹ *
        ((p : ℝ)^2 * ‖orderedTensorForm (fun w => γ w * G w)‖ *
          (max R 1)^(p-1) * ‖sourceNormalizedVector f - sourceNormalizedVector g‖) :=
      mul_le_mul_of_nonneg_left
        (sourceTensorGradient_sub_norm_le hp _ _ γ G R hf hg) (inv_nonneg.mpr hd.le)
    _ ≤ (Real.sqrt (Fintype.card D : ℝ))⁻¹ *
        ((p : ℝ)^2 * (L * Real.sqrt (Fintype.card D : ℝ)) *
          (max R 1)^(p-1) * ‖sourceNormalizedVector f - sourceNormalizedVector g‖) := by
      gcongr
    _ = _ := by field_simp; ring

theorem finite_source_field_normalized_bound
    {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {p : ℕ}
    (hp : 0 < p) (f : D → ℝ) (γ G : (Fin p → D) → ℝ)
    (R L : ℝ) (hL : 0 ≤ L) (hf : ‖sourceNormalizedVector f‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => γ w * G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ)) :
    ‖sourceNormalizedVector ((finiteSingleSourceQuery f γ).mulVec G)‖ ≤
      (p : ℝ) * L * R^(p-1) := by
  have hd : 0 < Real.sqrt (Fintype.card D : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos
  unfold sourceNormalizedVector
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ (Real.sqrt (Fintype.card D : ℝ))⁻¹ *
        (((p : ℝ) * L * R^(p-1)) * Real.sqrt (Fintype.card D : ℝ)) :=
      mul_le_mul_of_nonneg_left (finite_source_field_uniform_bound hp f γ G R L hL hf hG)
        (inv_nonneg.mpr hd.le)
    _ = _ := by field_simp

theorem finite_source_field_amplitude_bound
    {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {p : ℕ}
    (hp : 0 < p) (f : D → ℝ) (γ γ' G : (Fin p → D) → ℝ)
    (R L : ℝ) (hL : 0 ≤ L) (hf : ‖sourceNormalizedVector f‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => (γ w-γ' w) * G w)‖ ≤
      L * Real.sqrt (Fintype.card D : ℝ)) :
    ‖sourceNormalizedVector
        ((finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery f γ').mulVec G)‖ ≤
      (p : ℝ) * L * R^(p-1) := by
  have hd : 0 < Real.sqrt (Fintype.card D : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos
  have he : sourceNormalizedVector
      ((finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery f γ').mulVec G) =
      (Real.sqrt (Fintype.card D : ℝ))⁻¹ •
        sourceTensorGradient (sourceNormalizedVector f) (fun w => γ w-γ' w) G := by
    rw [← sourceTensorGradient_amplitude_sub hp, smul_sub, sourceNormalizedVector_sub]
    congr 1 <;> exact congrArg (fun v => (Real.sqrt (Fintype.card D : ℝ))⁻¹ • v)
      (finite_source_field_gradient _ _ G)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ (Real.sqrt (Fintype.card D : ℝ))⁻¹ *
        ((p : ℝ) * ‖orderedTensorForm (fun w => (γ w-γ' w) * G w)‖ *
          ‖sourceNormalizedVector f‖^(p-1)) :=
      mul_le_mul_of_nonneg_left (sourceTensorGradient_norm_le hp _ _ G) (inv_nonneg.mpr hd.le)
    _ ≤ (Real.sqrt (Fintype.card D : ℝ))⁻¹ *
        ((p : ℝ) * (L * Real.sqrt (Fintype.card D : ℝ)) * R^(p-1)) := by gcongr
    _ = _ := by field_simp; ring

/-- Separate query error from amplitude error under the same tensor sample. -/
theorem finite_source_field_perturbation_bound
    {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {p : ℕ}
    (hp : 0 < p) (f g : D → ℝ) (γ γ' G : (Fin p → D) → ℝ)
    (R L Ldiff : ℝ) (hLdiff : 0 ≤ Ldiff)
    (hf : ‖sourceNormalizedVector f‖ ≤ R) (hg : ‖sourceNormalizedVector g‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => γ w * G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ))
    (hdiff : ‖orderedTensorForm (fun w => (γ w-γ' w) * G w)‖ ≤
      Ldiff * Real.sqrt (Fintype.card D : ℝ)) :
    ‖sourceNormalizedVector
        ((finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery g γ').mulVec G)‖ ≤
      ((p : ℝ)^2 * L * (max R 1)^(p-1)) * ‖sourceNormalizedVector (f-g)‖ +
        (p : ℝ) * Ldiff * R^(p-1) := by
  have he : (finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery g γ').mulVec G =
      ((finiteSingleSourceQuery f γ).mulVec G - (finiteSingleSourceQuery g γ).mulVec G) +
        ((finiteSingleSourceQuery g γ).mulVec G - (finiteSingleSourceQuery g γ').mulVec G) := by abel
  rw [he, sourceNormalizedVector_add]
  exact (norm_add_le _ _).trans (add_le_add
    (finite_source_field_lipschitz hp f g γ G R L hf hg hG)
    (finite_source_field_amplitude_bound hp g γ γ' G R Ldiff hLdiff hg hdiff))

end AmpLean
