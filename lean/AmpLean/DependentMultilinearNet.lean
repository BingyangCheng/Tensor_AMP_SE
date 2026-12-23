import AmpLean.FiniteNormedNet

/-! Finite nets for multilinear maps with different input spaces in each
mode. All estimates are deterministic and apply simultaneously to every
query on the specified balls. -/

namespace AmpLean

theorem dependentMultilinear_opNorm_le_of_unit {M F : Type*} {E : M → Type*}
    [Fintype M] [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℝ (E m)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ContinuousMultilinearMap ℝ E F)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ q : (m : M) → E m, (∀ m, ‖q m‖ ≤ 1) → ‖f q‖ ≤ B) :
    ‖f‖ ≤ B := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro q
  let v : (m : M) → E m := fun m => ‖q m‖⁻¹ • q m
  have hv : ∀ m, ‖v m‖ ≤ 1 := by
    intro m
    simpa only [v, mem_closedBall_zero_iff] using inv_norm_smul_mem_unitClosedBall (q m)
  have hq : q = fun m => ‖q m‖ • v m := by
    funext m
    by_cases hm : q m = 0
    · simp [v, hm]
    · simp [v, smul_smul, norm_ne_zero_iff.mpr hm]
  have hf : f q = (∏ m, ‖q m‖) • f v := by
    conv_lhs => rw [hq]
    exact f.map_smul_univ _ _
  rw [hf, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]
  calc
    _ ≤ (∏ m, ‖q m‖) * B := mul_le_mul_of_nonneg_left (h v hv) (by positivity)
    _ = _ := mul_comm _ _

theorem dependentMultilinear_net_opNorm {M F : Type*} {E : M → Type*}
    [Fintype M] [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℝ (E m)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ContinuousMultilinearMap ℝ E F)
    (s : (m : M) → Finset (E m)) (δ B : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hsmall : (Fintype.card M : ℝ) * δ ≤ 1 / 2)
    (hs : ∀ m, ∀ v ∈ s m, ‖v‖ ≤ 1)
    (hcover : ∀ m, ∀ x : E m, ‖x‖ ≤ 1 → ∃ v ∈ s m, ‖x - v‖ ≤ δ)
    (hnet : ∀ v : (m : M) → E m, (∀ m, v m ∈ s m) → ‖f v‖ ≤ B) :
    ‖f‖ ≤ 2 * B := by
  classical
  have hbound : ‖f‖ ≤ B + ‖f‖ / 2 := by
    apply dependentMultilinear_opNorm_le_of_unit f _ (by positivity)
    intro q hq
    choose v hvs hclose using fun m => hcover m (q m) (hq m)
    have hq' : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 hq
    have hv' : ‖v‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun m => hs m _ (hvs m))
    have hdiff : ‖q - v‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 hclose
    have he : ‖f q - f v‖ ≤ ‖f‖ / 2 := by
      calc
        _ ≤ ‖f‖ * Fintype.card M * max ‖q‖ ‖v‖ ^ (Fintype.card M - 1) * ‖q - v‖ :=
          f.norm_image_sub_le q v
        _ ≤ ‖f‖ * Fintype.card M * 1 ^ (Fintype.card M - 1) * δ := by
          gcongr
          exact max_le hq' hv'
        _ ≤ ‖f‖ / 2 := by
          simp only [one_pow, mul_one]
          nlinarith [mul_le_mul_of_nonneg_left hsmall (norm_nonneg f)]
    calc
      ‖f q‖ ≤ ‖f v‖ + ‖f q - f v‖ := by
        have := norm_add_le (f v) (f q - f v)
        simpa only [add_sub_cancel] using this
      _ ≤ B + ‖f‖ / 2 := add_le_add (hnet v hvs) he
  linarith

end AmpLean

