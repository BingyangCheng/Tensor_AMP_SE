import AmpLean.OrderedTensorForm

/-! A dimension-sharp, uniform Gaussian injective-norm bound. The event
controls the whole ordered tensor, so queries need not be independent of it. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AmpLean

theorem measurable_gaussianTensorNorm {D : Type*} [Fintype D] {p : ℕ}
    (γ : (Fin p → D) → ℝ) :
    Measurable (fun G : (Fin p → D) → ℝ => ‖orderedTensorForm (fun w => γ w * G w)‖) := by
  apply Continuous.measurable
  exact (continuous_orderedTensorForm.comp (by fun_prop)).norm

theorem gaussian_tensor_norm_tail {D : Type*} [Fintype D] {p : ℕ}
    (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hγ : ∀ w, |γ w| ≤ a)
    (t : ℝ) (ht : 0 ≤ t) :
    (standardGaussianVector (Fin p → D)).real
      {G | 2 * t < ‖orderedTensorForm (fun w => γ w * G w)‖} ≤
      2 * ((4 * p + 5 : ℕ) : ℝ) ^ (p * Fintype.card D) *
        Real.exp (-t^2 / (2 * a^2)) := by
  classical
  obtain ⟨s, hs, hcard, hcover⟩ :=
    exists_unit_ball_net (E := EuclideanSpace ℝ D) (2 * (p + 1)) (by omega)
  have hcard' : s.card ≤ (4 * p + 5) ^ Fintype.card D := by
    simpa only [finrank_euclideanSpace, show 2 * (2 * (p + 1)) + 1 = 4 * p + 5 by omega] using hcard
  have hsmall : (Fintype.card (Fin p) : ℝ) * ((2 * (p + 1) : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [Fintype.card_fin, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  let F (G : (Fin p → D) → ℝ) := orderedTensorForm (fun w => γ w * G w)
  have hsub : {G | 2 * t < ‖F G‖} ⊆
      ⋃ u : Fin p → s, {G | t < ‖F G (fun k => (u k).val)‖} := by
    intro G hg
    by_contra hn
    have hall : ∀ u : Fin p → s, ‖F G (fun k => (u k).val)‖ ≤ t := by
      simpa only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] using hn
    have hbound := multilinear_net_opNorm (F G) s _ t (by positivity) ht hsmall hs
      (fun x hx => let ⟨v, hv, hdist⟩ := hcover x hx; ⟨v, hv, hdist.le⟩)
      (fun v hv => hall (fun k => ⟨v k, hv k⟩))
    exact (not_lt_of_ge hbound) hg
  calc
    _ ≤ (standardGaussianVector (Fin p → D)).real
        (⋃ u : Fin p → s, {G | t < ‖F G (fun k => (u k).val)‖}) :=
      measureReal_mono hsub
    _ ≤ ∑ u : Fin p → s, (standardGaussianVector (Fin p → D)).real
        {G | t < ‖F G (fun k => (u k).val)‖} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : Fin p → s, 2 * Real.exp (-t^2 / (2 * a^2)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact orderedTensorForm_gaussian_tail γ a ha hγ _ (fun k => hs _ (u k).property) t ht
    _ = (s.card : ℝ)^p * (2 * Real.exp (-t^2 / (2 * a^2))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ (((4 * p + 5 : ℕ) : ℝ) ^ Fintype.card D)^p *
        (2 * Real.exp (-t^2 / (2 * a^2))) := by
      gcongr
      exact_mod_cast hcard'
    _ = _ := by rw [← pow_mul, Nat.mul_comm (Fintype.card D) p]; ring

/-- Explicit O(sqrt(d)) threshold with an exponentially small failure
probability. Zero or signed interaction amplitudes are allowed. -/
theorem gaussian_tensor_norm_sqrt_dim_tail {D : Type*} [Fintype D] {p : ℕ}
    (γ : (Fin p → D) → ℝ) (a : ℝ) (ha : 0 < a) (hγ : ∀ w, |γ w| ≤ a)
    (u : ℝ) (hu : 0 ≤ u) :
    (standardGaussianVector (Fin p → D)).real
      {G | (2 * a * Real.sqrt (2 * ((p : ℝ) * Real.log (4 * p + 5 : ℕ) + u))) *
        Real.sqrt (Fintype.card D : ℝ) < ‖orderedTensorForm (fun w => γ w * G w)‖} ≤
      2 * Real.exp (-u * Fintype.card D) := by
  let b : ℝ := (4 * p + 5 : ℕ)
  let d : ℝ := Fintype.card D
  let c : ℝ := (p : ℝ) * Real.log b + u
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; exact_mod_cast (by omega : 1 ≤ 4 * p + 5)
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hb1)) hu
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h := gaussian_tensor_norm_tail γ a ha.le hγ
    (a * Real.sqrt (2 * c) * Real.sqrt d) (by positivity)
  have hs : (a * Real.sqrt (2 * c) * Real.sqrt d)^2 / (2 * a^2) = c * d := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd]
    field_simp
    ring
  have he : b ^ (p * Fintype.card D) = Real.exp (((p : ℝ) * Real.log b) * d) := by
    have hex : ((p : ℝ) * Real.log b) * d = ((p * Fintype.card D : ℕ) : ℝ) * Real.log b := by
      dsimp [d]
      push_cast
      ring
    rw [hex, Real.exp_nat_mul, Real.exp_log hb]
  change (standardGaussianVector (Fin p → D)).real
    {G | (2 * a * Real.sqrt (2 * c)) * Real.sqrt d <
      ‖orderedTensorForm (fun w => γ w * G w)‖} ≤ 2 * Real.exp (-u * d)
  have ht : 2 * (a * Real.sqrt (2 * c) * Real.sqrt d) =
      (2 * a * Real.sqrt (2 * c)) * Real.sqrt d := by ring
  rw [ht] at h
  calc
    _ ≤ 2 * b ^ (p * Fintype.card D) *
        Real.exp (-(a * Real.sqrt (2 * c) * Real.sqrt d)^2 / (2 * a^2)) := h
    _ = 2 * Real.exp (-u * d) := by
      rw [neg_div, hs, he, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [c]
      ring

end AmpLean
