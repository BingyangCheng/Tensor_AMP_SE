import AmpLean.NativeAspectRatioScale
import AmpLean.NativeAMPRecursion

/-! The reference ambient size is the geometric mean of the literal mode
cardinalities. Its power identity holds even for empty finite modes. -/

open Filter
open scoped Topology
namespace AmpLean

noncomputable def nativeReferenceSize {p : ℕ} (sizes : Fin p → ℝ) : ℝ :=
  (∏ n, sizes n) ^ ((p : ℝ)⁻¹)

theorem nativeReferenceSize_nonneg {p : ℕ} (sizes : Fin p → ℝ)
    (hs : ∀ n, 0 ≤ sizes n) : 0 ≤ nativeReferenceSize sizes :=
  Real.rpow_nonneg (Finset.prod_nonneg (fun n _ => hs n)) _

theorem nativeReferenceSize_pow {p : ℕ} (hp : p ≠ 0)
    (sizes : Fin p → ℝ) (hs : ∀ n, 0 ≤ sizes n) :
    nativeReferenceSize sizes ^ p = ∏ n, sizes n :=
  Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun n _ => hs n)) hp

theorem nativeReferenceSize_pos {p : ℕ} (sizes : Fin p → ℝ)
    (hs : ∀ n, 0 < sizes n) : 0 < nativeReferenceSize sizes :=
  Real.rpow_pos_of_pos (Finset.prod_pos (fun n _ => hs n)) _

theorem nativeReferenceSize_ratio_product {p : ℕ} (hp : p ≠ 0)
    (sizes : Fin p → ℝ) (hs : ∀ n, 0 ≤ sizes n)
    (hR : 0 < nativeReferenceSize sizes) :
    (∏ n, sizes n / nativeReferenceSize sizes) = 1 := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nativeReferenceSize_pow hp sizes hs]
  have hprod : (∏ n, sizes n) ≠ 0 := by
    rw [← nativeReferenceSize_pow hp sizes hs]
    exact ne_of_gt (pow_pos hR p)
  exact div_self hprod

theorem nativeReferenceSize_ratio_limit_product {p : ℕ} (hp : p ≠ 0)
    (sizes : ℕ → Fin p → ℝ) (hs : ∀ k n, 0 ≤ sizes k n)
    (hR : Tendsto (fun k => nativeReferenceSize (sizes k)) atTop atTop)
    (c : Fin p → ℝ)
    (hc : ∀ n, Tendsto (fun k => sizes k n/nativeReferenceSize (sizes k))
      atTop (𝓝 (c n))) : (∏ n, c n) = 1 := by
  have hprod := tendsto_finset_prod Finset.univ (fun n _ => hc n)
  have he : (fun k => ∏ n, sizes k n/nativeReferenceSize (sizes k)) =ᶠ[atTop]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [hR.eventually_gt_atTop 0] with k hk
    exact nativeReferenceSize_ratio_product hp (sizes k) (hs k) hk
  have hconst : Tendsto (fun k => ∏ n, sizes k n/nativeReferenceSize (sizes k))
      atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' he.symm
  exact tendsto_nhds_unique hprod hconst

theorem nativeReferenceSize_mode_growth {p : ℕ}
    (sizes : ℕ → Fin p → ℝ)
    (hR : Tendsto (fun k => nativeReferenceSize (sizes k)) atTop atTop)
    (c : Fin p → ℝ) (hpos : ∀ n, 0 < c n)
    (hc : ∀ n, Tendsto (fun k => sizes k n/nativeReferenceSize (sizes k))
      atTop (𝓝 (c n))) (n : Fin p) :
    Tendsto (fun k => sizes k n) atTop atTop := by
  have h := (hc n).pos_mul_atTop (hpos n) hR
  apply h.congr'
  filter_upwards [hR.eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ (ne_of_gt hk)

theorem nativeReferenceSize_finiteScale {p : ℕ} {I : Fin p → Type*}
    [∀ n, Fintype (I n)] (ν : ℝ) (n : Fin p) :
    nativeFiniteScale (I := I)
        (ν*nativeReferenceSize (fun m => (Fintype.card (I m) : ℝ))^(p-1)) n =
      (∏ m ∈ Finset.univ.erase n,
        (Fintype.card (I m) : ℝ) /
          nativeReferenceSize (fun k => (Fintype.card (I k) : ℝ))) / ν := by
  rw [nativeFiniteScale, ← Finset.prod_subtype (Finset.univ.erase n) (by simp)
      (fun m => (Fintype.card (I m) : ℝ)), Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ n),
    Finset.card_univ, Fintype.card_fin]
  simp only [div_div, mul_comm]

end AmpLean
