import Mathlib

/-! Bounded Lipschitz approximations to order-two pseudo-Lipschitz tests.
The norm is explicit; no identification of a Pi norm with Euclidean energy
is made here. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean

def PseudoLipschitzTwoWith {E : Type*} [SeminormedAddCommGroup E]
    (L : ℝ≥0) (f : E → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ (L : ℝ) * (1 + ‖x‖ + ‖y‖) * ‖x - y‖

theorem PseudoLipschitzTwoWith.continuous {E : Type*} [SeminormedAddCommGroup E]
    {L : ℝ≥0} {f : E → ℝ} (hf : PseudoLipschitzTwoWith L f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_locally_lipschitz (r := 1) (by norm_num)
    ((L : ℝ) * (2 + 2 * ‖x‖))
  intro y hy
  have hn : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa only [add_comm] using norm_le_insert' y x
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq, dist_eq_norm]
  exact (hf y x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg) (norm_nonneg _))

theorem PseudoLipschitzTwoWith.quadratic_bound {E : Type*}
    [SeminormedAddCommGroup E] {L : ℝ≥0} {f : E → ℝ}
    (hf : PseudoLipschitzTwoWith L f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖^2) := by
  refine ⟨|f 0| + 2 * (L : ℝ), by positivity, ?_⟩
  intro x
  have h := hf x 0
  simp only [norm_zero, add_zero, sub_zero] at h
  have hab := abs_add (f x - f 0) (f 0)
  rw [sub_add_cancel] at hab
  have hnorm : ‖x‖ ≤ 1 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hm := mul_le_mul_of_nonneg_left hnorm L.coe_nonneg
  nlinarith [L.coe_nonneg, mul_nonneg L.coe_nonneg (sq_nonneg ‖x‖),
    mul_nonneg (abs_nonneg (f 0)) (sq_nonneg ‖x‖)]

theorem PseudoLipschitzTwoWith.lipschitzOn_ball {E : Type*}
    [SeminormedAddCommGroup E] {L : ℝ≥0} {f : E → ℝ}
    (hf : PseudoLipschitzTwoWith L f) (R : ℝ≥0) :
    LipschitzOnWith (L * (1 + 2 * R)) f {x | ‖x‖ ≤ (R : ℝ)} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm]
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat]
  exact (hf x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by dsimp at hx hy; linarith) L.coe_nonneg) (norm_nonneg _))

theorem pseudoLipschitzTwo_bounded_extension {E : Type*}
    [SeminormedAddCommGroup E] (f : E → ℝ) (L : ℝ≥0)
    (hf : PseudoLipschitzTwoWith L f) (C : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ x, |f x| ≤ C * (1 + ‖x‖^2)) (R : ℝ≥0) :
    ∃ g : E → ℝ, LipschitzWith (L * (1 + 2 * R)) g ∧
      (∀ x, |g x| ≤ C * (1 + (R : ℝ)^2)) ∧
      (∀ x, ‖x‖ ≤ (R : ℝ) → g x = f x) := by
  obtain ⟨g, hg, heq⟩ := (hf.lipschitzOn_ball R).extend_real
  let B := C * (1 + (R : ℝ)^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨fun x => min (max (g x) (-B)) B, (hg.max_const (-B)).min_const B, ?_, ?_⟩
  · intro x
    change |min (max (g x) (-B)) B| ≤ B
    exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  · intro x hx
    have hb : |f x| ≤ B := (hgrowth x).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x, R.coe_nonneg]) hC)
    change min (max (g x) (-B)) B = f x
    rw [← heq hx, max_eq_left (abs_le.mp hb).1, min_eq_left (abs_le.mp hb).2]

noncomputable def clippedNormSquare {E : Type*} [SeminormedAddCommGroup E]
    (r : ℝ≥0) (x : E) : ℝ := (min ‖x‖ (r : ℝ))^2

theorem clippedNormSquare_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    (r : ℝ≥0) : LipschitzWith (2 * r) (clippedNormSquare (E := E) r) := by
  have hmin := (lipschitzWith_one_norm (E := E)).min_const (r : ℝ)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : 0 ≤ min ‖x‖ (r : ℝ) := le_min (norm_nonneg _) r.coe_nonneg
  have hy : 0 ≤ min ‖y‖ (r : ℝ) := le_min (norm_nonneg _) r.coe_nonneg
  have hd := hmin.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hd
  rw [Real.dist_eq, clippedNormSquare, clippedNormSquare,
    show (min ‖x‖ (r : ℝ))^2 - (min ‖y‖ (r : ℝ))^2 =
      (min ‖x‖ (r : ℝ) - min ‖y‖ (r : ℝ)) *
        (min ‖x‖ (r : ℝ) + min ‖y‖ (r : ℝ)) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  calc
    _ ≤ dist x y * ((r : ℝ) + r) := mul_le_mul hd
      (add_le_add (min_le_right _ _) (min_le_right _ _))
      (add_nonneg hx hy) dist_nonneg
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring

theorem clippedNormSquare_bounds {E : Type*} [SeminormedAddCommGroup E]
    (r : ℝ≥0) (x : E) :
    0 ≤ clippedNormSquare r x ∧ clippedNormSquare r x ≤ ‖x‖^2 ∧
      clippedNormSquare r x ≤ (r : ℝ)^2 := by
  have h := le_min (norm_nonneg x) r.coe_nonneg
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · exact (sq_le_sq₀ h (norm_nonneg x)).mpr (min_le_left _ _)
  · exact (sq_le_sq₀ h r.coe_nonneg).mpr (min_le_right _ _)

theorem bounded_extension_tail_bound {E : Type*} [SeminormedAddCommGroup E]
    (f g : E → ℝ) (C : ℝ) (hC : 0 ≤ C) (r : ℝ≥0) (hr : 1 ≤ (r : ℝ))
    (hf : ∀ x, |f x| ≤ C * (1 + ‖x‖^2))
    (hg : ∀ x, |g x| ≤ C * (1 + (2 * (r : ℝ))^2))
    (heq : ∀ x, ‖x‖ ≤ 2 * (r : ℝ) → g x = f x) (x : E) :
    |f x - g x| ≤ 4 * C * (‖x‖^2 - clippedNormSquare r x) := by
  by_cases hx : ‖x‖ ≤ 2 * (r : ℝ)
  · rw [heq x hx, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (clippedNormSquare_bounds r x).2.1)
  · have hx' : 2 * (r : ℝ) < ‖x‖ := lt_of_not_ge hx
    have hclip : clippedNormSquare r x = (r : ℝ)^2 := by
      unfold clippedNormSquare
      rw [min_eq_right (by linarith)]
    rw [hclip]
    have hpoly : 2 + ‖x‖^2 + (2 * (r : ℝ))^2 ≤
        4 * (‖x‖^2 - (r : ℝ)^2) := by
      nlinarith [sq_nonneg (‖x‖ - 2 * (r : ℝ)),
        mul_nonneg (show 0 ≤ ‖x‖ - 2 * (r : ℝ) by linarith)
          (show 0 ≤ ‖x‖ + 2 * (r : ℝ) by positivity)]
    calc
      _ ≤ |f x| + |g x| := abs_sub _ _
      _ ≤ C * (1 + ‖x‖^2) + C * (1 + (2 * (r : ℝ))^2) := add_le_add (hf x) (hg x)
      _ ≤ 4 * C * (‖x‖^2 - (r : ℝ)^2) := by nlinarith [mul_le_mul_of_nonneg_left hpoly hC]

end AmpLean
