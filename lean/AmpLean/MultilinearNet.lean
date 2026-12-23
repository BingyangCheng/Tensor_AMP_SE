import AmpLean.FiniteNormedNet

/-! Deterministic reduction of a multilinear operator norm to a finite net.
The reduction holds pointwise for every tensor, before taking probabilities. -/

namespace AmpLean

theorem multilinear_opNorm_le_of_unit {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ q : I → E, (∀ i, ‖q i‖ ≤ 1) → ‖f q‖ ≤ B) : ‖f‖ ≤ B := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro q
  let v : I → E := fun i => ‖q i‖⁻¹ • q i
  have hv : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    simpa only [v, mem_closedBall_zero_iff] using inv_norm_smul_mem_unitClosedBall (q i)
  have hq : q = fun i => ‖q i‖ • v i := by
    funext i
    by_cases hi : q i = 0
    · simp [v, hi]
    · simp [v, smul_smul, norm_ne_zero_iff.mpr hi]
  have hf : f q = (∏ i, ‖q i‖) • f v := by
    conv_lhs => rw [hq]
    exact f.map_smul_univ _ _
  rw [hf, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]
  calc
    _ ≤ (∏ i, ‖q i‖) * B := mul_le_mul_of_nonneg_left (h v hv) (by positivity)
    _ = _ := mul_comm _ _

/-- A radius δ net with card(I) δ ≤ 1/2 controls the entire operator norm. -/
theorem multilinear_net_opNorm {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ)
    (s : Finset E) (δ B : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hsmall : (Fintype.card I : ℝ) * δ ≤ 1 / 2)
    (hs : ∀ v ∈ s, ‖v‖ ≤ 1)
    (hcover : ∀ x : E, ‖x‖ ≤ 1 → ∃ v ∈ s, ‖x - v‖ ≤ δ)
    (hnet : ∀ v : I → E, (∀ i, v i ∈ s) → ‖f v‖ ≤ B) :
    ‖f‖ ≤ 2 * B := by
  classical
  have hbound : ‖f‖ ≤ B + ‖f‖ / 2 := by
    apply multilinear_opNorm_le_of_unit f _ (by positivity)
    intro q hq
    choose v hvs hclose using fun i => hcover (q i) (hq i)
    have hq' : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 hq
    have hv' : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => hs _ (hvs i))
    have hdiff : ‖q - v‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 hclose
    have he : ‖f q - f v‖ ≤ ‖f‖ / 2 := by
      calc
        _ ≤ ‖f‖ * Fintype.card I * max ‖q‖ ‖v‖ ^ (Fintype.card I - 1) * ‖q - v‖ :=
          f.norm_image_sub_le q v
        _ ≤ ‖f‖ * Fintype.card I * 1 ^ (Fintype.card I - 1) * δ := by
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
