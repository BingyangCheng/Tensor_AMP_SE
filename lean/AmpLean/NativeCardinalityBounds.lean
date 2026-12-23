import AmpLean.NativeCardinalityRegime
import AmpLean.NativeModeFieldEvent

/-! A single finite prefix yields every size and deterministic operator
bound needed by the empirical-coefficient AMP transfer. -/

open Filter
open scoped Topology
namespace AmpLean

theorem nativeMode_sum_split {S : Type*} [Fintype S] [DecidableEq S]
    (sizes : S → ℝ) (n : S) :
    sizes n + (∑ m : {m : S // m ≠ n}, sizes m) = ∑ m, sizes m := by
  rw [← Finset.sum_subtype (Finset.univ.erase n) (by simp) sizes]
  exact Finset.add_sum_erase Finset.univ sizes (Finset.mem_univ n)

theorem finite_real_limits_eventually_bounded {S : Type*} [Fintype S]
    (v : ℕ → S → ℝ) (x : S → ℝ)
    (hv : ∀ n, Tendsto (fun k => v k n) atTop (𝓝 (x n))) :
    ∃ a, 0 ≤ a ∧ ∀ᶠ k in atTop, ∀ n, |v k n| ≤ a := by
  let a : ℝ := 1+∑ n, |x n|
  refine ⟨a, by dsimp [a]; positivity, Filter.eventually_all.mpr ?_⟩
  intro n
  have h := (continuous_abs.continuousAt.tendsto.comp (hv n)).eventually
    (gt_mem_nhds (by linarith : |x n| < |x n|+1))
  filter_upwards [h] with k hk
  dsimp only [Function.comp_def] at hk
  have hx := Finset.single_le_sum (fun m _ => abs_nonneg (x m)) (Finset.mem_univ n)
  dsimp [a]
  linarith

section Regime
variable {p : ℕ} {I : ℕ → Fin p → Type*} [∀ k n, Fintype (I k n)]
    (hp : 0 < p)
    (hR : Tendsto (fun k => nativeCardinalityReference (I k)) atTop atTop)
    (c : Fin p → ℝ) (hpos : ∀ n, 0 < c n)
    (hc : ∀ n, Tendsto (fun k =>
      (Fintype.card (I k n) : ℝ)/nativeCardinalityReference (I k)) atTop (𝓝 (c n)))

include hR hpos hc
theorem nativeCardinalityRegime_totalModeRatio_limit (n : Fin p) :
    Tendsto (fun k => (∑ m, (Fintype.card (I k m) : ℝ)) /
      (Fintype.card (I k n) : ℝ)) atTop (𝓝 ((∑ m, c m)/c n)) := by
  have ht := nativeTotalAspectRatio_limit (fun k m => (Fintype.card (I k m) : ℝ))
    (fun k => nativeCardinalityReference (I k)) c hc
  have h := ht.div (hc n) (ne_of_gt (hpos n))
  apply h.congr'
  filter_upwards [hR.eventually_gt_atTop 0] with k hk
  exact div_div_div_cancel_right₀ (ne_of_gt hk) _ _

include hp hR hpos hc
theorem nativeCardinalityRegime_common_prefix {P : Fin p → Type*}
    [∀ n, Fintype (P n)] (C : ((n : Fin p) → P n) → ℝ)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ N a Z, 0 ≤ a ∧ 0 ≤ Z ∧ ∀ k ≥ N,
      (∀ n, Nonempty (I k n)) ∧
      0 < nativeCardinalityNoiseScale (I k) ν ∧
      (∀ n, |nativeFiniteScale (I := I k) (nativeCardinalityNoiseScale (I k) ν) n| ≤ a) ∧
      (∀ n, nativeGaussianFieldThreshold (I₀ := I k n)
        (I := fun m : {m : Fin p // m ≠ n} => I k m)
        (nativeModeCore C n) (nativeCardinalityNoiseScale (I k) ν) ≤ Z) := by
  obtain ⟨a,ha,hα⟩ := finite_real_limits_eventually_bounded
    (fun k n => nativeFiniteScale (I := I k) (nativeCardinalityNoiseScale (I k) ν) n)
    (fun n => 1/(ν*c n)) (nativeCardinalityRegime_finiteScale_limit hp hR c hpos hc ν hν)
  obtain ⟨r,hr,hsize⟩ := finite_real_limits_eventually_bounded
    (fun k n => (∑ m, (Fintype.card (I k m) : ℝ))/(Fintype.card (I k n) : ℝ))
    (fun n => (∑ m, c m)/c n) (nativeCardinalityRegime_totalModeRatio_limit hR c hpos hc)
  let Z : ℝ := ∑ m, nativeCoreL1 (nativeModeCore C m) *
    rectangularGaussianThreshold (Fintype.card {n : Fin p // n ≠ m}+1) 1 * Real.sqrt (r*a)
  have hZ : 0 ≤ Z := by
    apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg (mul_nonneg (nativeCoreL1_nonneg _)
      (rectangularGaussianThreshold_nonneg _ _ (by norm_num))) (Real.sqrt_nonneg _)
  have hall : ∀ᶠ k in atTop,
      (∀ n, Nonempty (I k n)) ∧ 0 < nativeCardinalityNoiseScale (I k) ν ∧
      (∀ n, |nativeFiniteScale (I := I k) (nativeCardinalityNoiseScale (I k) ν) n| ≤ a) ∧
      (∀ n, nativeGaussianFieldThreshold (I₀ := I k n)
        (I := fun m : {m : Fin p // m ≠ n} => I k m)
        (nativeModeCore C n) (nativeCardinalityNoiseScale (I k) ν) ≤ Z) := by
    filter_upwards [nativeCardinalityRegime_eventually_nonempty hp hR c hpos hc,
      hR.eventually_gt_atTop 0, hα, hsize] with k hk hRk hαk hsizek
    have hn : 0 < nativeCardinalityNoiseScale (I k) ν := mul_pos hν (pow_pos hRk _)
    refine ⟨hk,hn,hαk,?_⟩
    intro n
    apply nativeModeFieldThreshold_common_bound C _ hn.le r a
    · intro m
      rw [nativeMode_sum_split (fun m => (Fintype.card (I k m) : ℝ)) m]
      exact (le_abs_self _).trans (hsizek m)
    · intro m
      exact (le_abs_self _).trans (hαk m)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hall
  exact ⟨N,a,Z,ha,hZ,hN⟩

end Regime
end AmpLean
