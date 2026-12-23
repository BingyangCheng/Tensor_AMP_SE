import AmpLean.SourceFieldStability

/-! Dimension-normalized Euclidean estimates for finite source arrays.
These estimates apply to arbitrary, including trajectory-dependent, arrays. -/

open scoped NNReal

namespace AmpLean

theorem sourceNormalizedVector_norm_sq {D : Type*} [Fintype D] (f : D → ℝ) :
    ‖sourceNormalizedVector f‖^2 = (Fintype.card D : ℝ)⁻¹ * ∑ i, (f i)^2 := by
  unfold sourceNormalizedVector
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem sourceNormalizedVector_pointwise_bound {D : Type*} [Fintype D]
    (f g : D → ℝ) (B : ℝ) (hB : 0 ≤ B) (hfg : ∀ i, |f i| ≤ B * |g i|) :
    ‖sourceNormalizedVector f‖ ≤ B * ‖sourceNormalizedVector g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow, sourceNormalizedVector_norm_sq, sourceNormalizedVector_norm_sq]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ i, B^2 * (g i)^2 := by
      gcongr with i
      simpa only [mul_pow, sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (abs_nonneg _))).mpr (hfg i)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem sourceNormalizedVector_sum_bound {D J : Type*} [Fintype D] [Fintype J]
    (f : J → D → ℝ) :
    ‖sourceNormalizedVector (fun i => ∑ j, f j i)‖ ≤ ∑ j, ‖sourceNormalizedVector (f j)‖ := by
  have he : sourceNormalizedVector (fun i => ∑ j, f j i) =
      ∑ j, sourceNormalizedVector (f j) := by
    ext i
    have hs : (∑ j, sourceNormalizedVector (f j)) i =
        ∑ j, sourceNormalizedVector (f j) i := map_sum (EuclideanSpace.proj i) _ _
    rw [hs]
    simp [sourceNormalizedVector, Finset.mul_sum]
  rw [he]
  exact norm_sum_le _ _

/-- The finite Onsager sum is bounded using coefficient magnitudes and
the normalized norms of its actual history queries. -/
theorem sourceNormalizedReaction_bound {D J S : Type*} [Fintype D] [Fintype J]
    (σ : D → S) (F : J → D → ℝ) (b : J → S → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ j s, |b j s| ≤ B) :
    ‖sourceNormalizedVector (fun i => ∑ j, F j i * b j (σ i))‖ ≤
      B * ∑ j, ‖sourceNormalizedVector (F j)‖ := by
  apply (sourceNormalizedVector_sum_bound _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply sourceNormalizedVector_pointwise_bound _ (F j) B hB
  intro i
  rw [abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb j (σ i)) (abs_nonneg _)

theorem sourceNormalizedReaction_sub_bound {D J S : Type*} [Fintype D] [Fintype J]
    (σ : D → S) (F F' : J → D → ℝ) (b b' : J → S → ℝ)
    (B ρ : ℝ) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hb : ∀ j s, |b j s| ≤ B) (hdiff : ∀ j s, |b j s-b' j s| ≤ ρ) :
    ‖sourceNormalizedVector
      ((fun i => ∑ j, F j i * b j (σ i)) - (fun i => ∑ j, F' j i * b' j (σ i)))‖ ≤
      B * ∑ j, ‖sourceNormalizedVector (F j-F' j)‖ +
        ρ * ∑ j, ‖sourceNormalizedVector (F' j)‖ := by
  have he : (fun i => ∑ j, F j i * b j (σ i)) - (fun i => ∑ j, F' j i * b' j (σ i)) =
      (fun i => ∑ j, (F j i-F' j i) * b j (σ i)) +
        (fun i => ∑ j, F' j i * (b j (σ i)-b' j (σ i))) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he, sourceNormalizedVector_add]
  exact (norm_add_le _ _).trans (add_le_add
    (sourceNormalizedReaction_bound σ (fun j => F j-F' j) b B hB hb)
    (sourceNormalizedReaction_bound σ F' (fun j s => b j s-b' j s) ρ hρ hdiff))

theorem sourceNormalizedRowMap_sub_bound {D : Type*} [Fintype D] {E : D → Type*}
    [∀ i, SeminormedAddCommGroup (E i)]
    (φ : (i : D) → E i → ℝ) (K : ℝ≥0) (hφ : ∀ i, LipschitzWith K (φ i))
    (x y : (i : D) → E i) :
    ‖sourceNormalizedVector (fun i => φ i (x i)-φ i (y i))‖ ≤
      (K : ℝ) * ‖sourceNormalizedVector (fun i => ‖x i-y i‖)‖ := by
  apply sourceNormalizedVector_pointwise_bound _ _ K K.coe_nonneg
  intro i
  simpa only [Real.dist_eq, dist_eq_norm, abs_of_nonneg (norm_nonneg _)] using
    (hφ i).dist_le_mul (x i) (y i)

theorem sourceNormalizedRowMap_growth {D : Type*} [Fintype D] {E : D → Type*}
    [∀ i, SeminormedAddCommGroup (E i)]
    (φ : (i : D) → E i → ℝ) (K : ℝ≥0) (hφ : ∀ i, LipschitzWith K (φ i))
    (x : (i : D) → E i) :
    ‖sourceNormalizedVector (fun i => φ i (x i))‖ ≤
      (K : ℝ) * ‖sourceNormalizedVector (fun i => ‖x i‖)‖ +
        ‖sourceNormalizedVector (fun i => φ i 0)‖ := by
  have h := sourceNormalizedRowMap_sub_bound φ K hφ x (fun _ => 0)
  simp only [sub_zero] at h
  have he : (fun i => φ i (x i)) =
      (fun i => φ i (x i)-φ i 0) + (fun i => φ i 0) := by ext i; simp
  rw [he, sourceNormalizedVector_add]
  exact (norm_add_le _ _).trans (add_le_add_right h _)

end AmpLean
