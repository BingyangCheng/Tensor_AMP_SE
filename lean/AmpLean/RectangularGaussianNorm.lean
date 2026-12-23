import AmpLean.RectangularTensorForm

/-! Uniform Gaussian operator bounds for rectangular tensors. The entropy
depends on the sum of the ambient mode dimensions, not their product. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AmpLean

theorem measurable_rectangularGaussianNorm {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)] (γ : ((m : M) → I m) → ℝ) :
    Measurable (fun G : ((m : M) → I m) → ℝ =>
      ‖rectangularTensorForm (fun w => γ w * G w)‖) := by
  exact (continuous_rectangularTensorForm.comp (by fun_prop)).norm.measurable

theorem rectangular_gaussian_norm_tail {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    (γ : ((m : M) → I m) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ w, |γ w| ≤ a)
    (t : ℝ) (ht : 0 ≤ t) :
    (standardGaussianVector ((m : M) → I m)).real
      {G | 2*t < ‖rectangularTensorForm (fun w => γ w * G w)‖} ≤
      2 * ((4 * Fintype.card M + 5 : ℕ) : ℝ) ^ (∑ m, Fintype.card (I m)) *
        Real.exp (-t^2 / (2*a^2)) := by
  classical
  choose s hs hcard hcover using fun m : M =>
    exists_unit_ball_net (E := EuclideanSpace ℝ (I m))
      (2 * (Fintype.card M + 1)) (by omega)
  have hcard' (m : M) : (s m).card ≤
      (4 * Fintype.card M + 5) ^ Fintype.card (I m) := by
    simpa only [finrank_euclideanSpace,
      show 2 * (2 * (Fintype.card M + 1)) + 1 = 4 * Fintype.card M + 5 by omega]
      using hcard m
  have hsmall : (Fintype.card M : ℝ) *
      ((2 * (Fintype.card M + 1) : ℕ) : ℝ)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  let F (G : ((m : M) → I m) → ℝ) := rectangularTensorForm (fun w => γ w * G w)
  have hsub : {G | 2*t < ‖F G‖} ⊆
      ⋃ u : (m : M) → s m, {G | t < ‖F G (fun m => (u m).val)‖} := by
    intro G hg
    by_contra hn
    have hall : ∀ u : (m : M) → s m, ‖F G (fun m => (u m).val)‖ ≤ t := by
      simpa only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] using hn
    have hbound := dependentMultilinear_net_opNorm (F G) s _ t
      (by positivity) ht hsmall hs
      (fun m x hx => let ⟨v,hv,hd⟩ := hcover m x hx; ⟨v,hv,hd.le⟩)
      (fun v hv => hall (fun m => ⟨v m,hv m⟩))
    exact (not_lt_of_ge hbound) hg
  have hc : (∏ m, ((s m).card : ℝ)) ≤
      ((4 * Fintype.card M + 5 : ℕ) : ℝ) ^ (∑ m, Fintype.card (I m)) := by
    calc
      _ ≤ ∏ m, ((4 * Fintype.card M + 5 : ℕ) : ℝ) ^ Fintype.card (I m) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        intro m hm
        exact_mod_cast hcard' m
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  calc
    _ ≤ (standardGaussianVector ((m : M) → I m)).real
        (⋃ u : (m : M) → s m, {G | t < ‖F G (fun m => (u m).val)‖}) :=
      measureReal_mono hsub
    _ ≤ ∑ u : (m : M) → s m, (standardGaussianVector ((m : M) → I m)).real
        {G | t < ‖F G (fun m => (u m).val)‖} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : (m : M) → s m, 2 * Real.exp (-t^2/(2*a^2)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact rectangularTensorForm_gaussian_tail γ a ha hγ _
        (fun m => hs m _ (u m).property) t ht
    _ = (∏ m, ((s m).card : ℝ)) * (2 * Real.exp (-t^2/(2*a^2))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_prod]
    _ ≤ (((4 * Fintype.card M + 5 : ℕ) : ℝ) ^ (∑ m, Fintype.card (I m))) *
        (2 * Real.exp (-t^2/(2*a^2))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem rectangular_gaussian_norm_sqrt_dim_tail {M : Type*} {I : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    (γ : ((m : M) → I m) → ℝ) (a : ℝ) (ha : 0 < a) (hγ : ∀ w, |γ w| ≤ a)
    (u : ℝ) (hu : 0 ≤ u) :
    (standardGaussianVector ((m : M) → I m)).real
      {G | (2*a*Real.sqrt (2*(Real.log (4 * Fintype.card M + 5 : ℕ) + u))) *
        Real.sqrt (∑ m, (Fintype.card (I m) : ℝ)) <
        ‖rectangularTensorForm (fun w => γ w * G w)‖} ≤
      2 * Real.exp (-u * ∑ m, (Fintype.card (I m) : ℝ)) := by
  let b : ℝ := (4 * Fintype.card M + 5 : ℕ)
  let d : ℝ := ∑ m, (Fintype.card (I m) : ℝ)
  let c : ℝ := Real.log b + u
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card M + 5)
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg hb1) hu
  have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h := rectangular_gaussian_norm_tail γ a ha.le hγ
    (a * Real.sqrt (2*c) * Real.sqrt d) (by positivity)
  have hs : (a * Real.sqrt (2*c) * Real.sqrt d)^2/(2*a^2) = c*d := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd]
    field_simp
    ring
  have he : b ^ (∑ m, Fintype.card (I m)) = Real.exp (Real.log b * d) := by
    have hex : Real.log b * d =
        ((∑ m, Fintype.card (I m) : ℕ) : ℝ) * Real.log b := by
      dsimp [d]
      push_cast
      ring
    rw [hex, Real.exp_nat_mul, Real.exp_log hb]
  change (standardGaussianVector ((m : M) → I m)).real
    {G | (2*a*Real.sqrt (2*c))*Real.sqrt d <
      ‖rectangularTensorForm (fun w => γ w * G w)‖} ≤ 2*Real.exp (-u*d)
  have ht : 2*(a*Real.sqrt (2*c)*Real.sqrt d) =
      (2*a*Real.sqrt (2*c))*Real.sqrt d := by ring
  rw [ht] at h
  calc
    _ ≤ 2 * b ^ (∑ m, Fintype.card (I m)) *
        Real.exp (-(a*Real.sqrt (2*c)*Real.sqrt d)^2/(2*a^2)) := h
    _ = 2*Real.exp (-u*d) := by
      rw [neg_div, hs, he, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [c]
      ring

noncomputable def rectangularGaussianThreshold (p : ℕ) (a : ℝ) : ℝ :=
  2*a*Real.sqrt (2*(Real.log (4*p+5 : ℕ)+1))

theorem rectangularGaussianThreshold_nonneg (p : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ rectangularGaussianThreshold p a := by
  unfold rectangularGaussianThreshold
  positivity

theorem rectangular_gaussian_norm_failure_limit {M : Type*} {I : ℕ → M → Type*}
    [Fintype M] [DecidableEq M] [∀ n m, Fintype (I n m)]
    (γ : (n : ℕ) → ((m : M) → I n m) → ℝ)
    (a : ℝ) (ha : 0 < a) (hγ : ∀ n w, |γ n w| ≤ a)
    (hdim : Tendsto (fun n => ∑ m, (Fintype.card (I n m) : ℝ)) atTop atTop) :
    Tendsto (fun n => (standardGaussianVector ((m : M) → I n m)).real
      {G | rectangularGaussianThreshold (Fintype.card M) a *
        Real.sqrt (∑ m, (Fintype.card (I n m) : ℝ)) <
        ‖rectangularTensorForm (fun w => γ n w * G w)‖}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (show (standardGaussianVector ((m : M) → I n m)).real
      {G | rectangularGaussianThreshold (Fintype.card M) a *
        Real.sqrt (∑ m, (Fintype.card (I n m) : ℝ)) <
        ‖rectangularTensorForm (fun w => γ n w * G w)‖} ≤
      2*Real.exp (-(∑ m, (Fintype.card (I n m) : ℝ))) from by
        simpa only [rectangularGaussianThreshold, neg_mul, one_mul] using
          rectangular_gaussian_norm_sqrt_dim_tail (γ n) a ha (hγ n) 1 (by norm_num)))
  simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2

end AmpLean
