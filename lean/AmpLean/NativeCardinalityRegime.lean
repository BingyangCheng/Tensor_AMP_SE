import AmpLean.NativeReferenceSize
import AmpLean.NativeSparsePopulationReaction

/-! The finite scales and species proportions are consequences of the
original proportional-growth regime on literal finite row cardinalities. -/

open Filter
open scoped Topology
namespace AmpLean

noncomputable def nativeCardinalityReference {p : ℕ} (I : Fin p → Type*)
    [∀ n, Fintype (I n)] : ℝ :=
  nativeReferenceSize (fun n => (Fintype.card (I n) : ℝ))

noncomputable def nativeCardinalityNoiseScale {p : ℕ} (I : Fin p → Type*)
    [∀ n, Fintype (I n)] (ν : ℝ) : ℝ :=
  ν*(nativeCardinalityReference I)^(p-1)

theorem nativeCardinalityNoiseScale_nonneg {p : ℕ} (I : Fin p → Type*)
    [∀ n, Fintype (I n)] (ν : ℝ) (hν : 0 ≤ ν) :
    0 ≤ nativeCardinalityNoiseScale I ν := by
  exact mul_nonneg hν (pow_nonneg
    (nativeReferenceSize_nonneg (fun n => (Fintype.card (I n) : ℝ))
      (fun n => Nat.cast_nonneg _)) _)

section Regime
variable {p : ℕ} {I : ℕ → Fin p → Type*} [∀ k n, Fintype (I k n)]
    (hp : 0 < p)
    (hR : Tendsto (fun k => nativeCardinalityReference (I k)) atTop atTop)
    (c : Fin p → ℝ) (hpos : ∀ n, 0 < c n)
    (hc : ∀ n, Tendsto (fun k =>
      (Fintype.card (I k n) : ℝ)/nativeCardinalityReference (I k)) atTop (𝓝 (c n)))

include hp hR hc
theorem nativeCardinalityRegime_product : (∏ n, c n) = 1 :=
  nativeReferenceSize_ratio_limit_product (ne_of_gt hp)
    (fun k n => (Fintype.card (I k n) : ℝ)) (fun k n => Nat.cast_nonneg _)
    hR c hc

include hR hpos hc
theorem nativeCardinalityRegime_mode_growth (n : Fin p) :
    Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop :=
  nativeReferenceSize_mode_growth (fun k n => (Fintype.card (I k n) : ℝ))
    hR c hpos hc n

include hR hpos hc
theorem nativeCardinalityRegime_eventually_nonempty :
    ∀ᶠ k in atTop, ∀ n, Nonempty (I k n) := by
  apply Filter.eventually_all.mpr
  intro n
  filter_upwards [(nativeCardinalityRegime_mode_growth hp hR c hpos hc n).eventually_gt_atTop 0]
    with k hk
  exact Fintype.card_pos_iff.mp (by exact_mod_cast hk)

include hp hR hpos hc
theorem nativeCardinalityRegime_finiteScale_limit (ν : ℝ) (hν : 0 < ν) (n : Fin p) :
    Tendsto (fun k => nativeFiniteScale (I := I k) (nativeCardinalityNoiseScale (I k) ν) n)
      atTop (𝓝 (1/(ν*c n))) := by
  have hprod := tendsto_finset_prod (Finset.univ.erase n) (fun m _ => hc m)
  have hlim := hprod.div_const ν
  have hn := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ n)
  rw [nativeCardinalityRegime_product hp hR c hc] at hn
  have he : (∏ m ∈ Finset.univ.erase n, c m)/ν = 1/(ν*c n) := by
    have hm : (∏ m ∈ Finset.univ.erase n, c m) = 1/c n :=
      (eq_div_iff (ne_of_gt (hpos n))).mpr (by simpa only [mul_comm] using hn)
    rw [hm]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  rw [he] at hlim
  simpa only [nativeCardinalityNoiseScale, nativeCardinalityReference,
    nativeReferenceSize_finiteScale] using hlim

include hR hpos hc
theorem nativeCardinalityRegime_species_limit (n : Fin p) :
    Tendsto (fun k => sourceSpeciesProportion
      (Sigma.fst : ((m : Fin p) × I k m) → Fin p) n)
      atTop (𝓝 (c n/(∑ m, c m))) := by
  have hsum : 0 < ∑ m, c m := Finset.sum_pos'
    (fun m _ => (hpos m).le) ⟨n, Finset.mem_univ _, hpos n⟩
  have ht := nativeTotalAspectRatio_limit (fun k m => (Fintype.card (I k m) : ℝ))
    (fun k => nativeCardinalityReference (I k)) c hc
  have h := (hc n).div ht (ne_of_gt hsum)
  apply h.congr'
  filter_upwards [hR.eventually_gt_atTop 0] with k hk
  change ((Fintype.card (I k n) : ℝ)/nativeCardinalityReference (I k)) /
    ((∑ m, (Fintype.card (I k m) : ℝ))/nativeCardinalityReference (I k)) = _
  rw [nativeSpeciesProportion]
  by_cases hs : (∑ m, (Fintype.card (I k m) : ℝ)) = 0
  · simp only [hs, zero_div, div_zero]
  · field_simp [ne_of_gt hk, hs]

include hc
theorem nativeCardinalityRegime_sourceScale_limit (ν : ℝ) :
    Tendsto (fun k => nativeSourceInteractionScale p
      (Fintype.card ((m : Fin p) × I k m)) (nativeCardinalityNoiseScale (I k) ν))
      atTop (𝓝 (nativeSourceInteractionScale p (∑ m, c m) ν)) := by
  simpa only [Fintype.card_sigma, Nat.cast_sum, nativeCardinalityNoiseScale] using
    nativeSourceInteractionScale_aspect_limit (fun k m => (Fintype.card (I k m) : ℝ))
      (fun k => nativeCardinalityReference (I k)) ν c hc

include hp hpos hc
theorem nativeCardinalityRegime_fixedScaleRatio_limit (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun k => nativeSourceInteractionScale p (∑ m, c m) ν /
      nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I k m))
        (nativeCardinalityNoiseScale (I k) ν)) atTop (𝓝 (1 : ℝ)) := by
  let n : Fin p := ⟨0, hp⟩
  simpa only [Fintype.card_sigma, Nat.cast_sum, nativeCardinalityNoiseScale] using
    nativeFixedScaleRatio_limit (fun k m => (Fintype.card (I k m) : ℝ))
      (fun k => nativeCardinalityReference (I k)) ν hν c hc hpos n

include hp hR hpos hc
theorem nativeCardinalityRegime_reactionScale (ν : ℝ) (hν : 0 < ν) :
    (fun n => 1/(ν*c n)) = nativeSparseReactionScale
      (nativeSourceInteractionScale p (∑ m, c m) ν) (fun n => c n/(∑ m, c m)) := by
  funext n
  exact (nativeSparseReactionScale_original c ν hν hpos
    (nativeCardinalityRegime_product hp hR c hc) n).symm

end Regime
end AmpLean
