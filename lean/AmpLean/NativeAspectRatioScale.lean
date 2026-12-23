import AmpLean.NativeFixedInteractionField
import AmpLean.NativeSparseNormalization

/-! The fixed source scale and species proportions follow from the
original proportional-growth ratios. The g/g_I limit is proved for the
literal noise scaling nu_I = nu I^(p-1). -/

open Filter
open scoped Topology

namespace AmpLean

theorem nativeSourceInteractionScale_reference (p : ℕ) (L R ν : ℝ) :
    nativeSourceInteractionScale p L (ν*R^(p-1)) =
      nativeSourceInteractionScale p (L/R) ν := by
  unfold nativeSourceInteractionScale
  congr 1
  rw [div_pow]
  field_simp
  ring

theorem continuous_nativeSourceInteractionScale (p : ℕ) (ν : ℝ) :
    Continuous (fun L : ℝ => nativeSourceInteractionScale p L ν) := by
  unfold nativeSourceInteractionScale
  exact Real.continuous_sqrt.comp (continuous_id.pow _ |>.div_const _)

section Ratios
variable {p : ℕ}

theorem nativeTotalAspectRatio_limit (sizes : ℕ → Fin p → ℝ)
    (R : ℕ → ℝ) (c : Fin p → ℝ)
    (hc : ∀ n, Tendsto (fun k => sizes k n/R k) atTop (𝓝 (c n))) :
    Tendsto (fun k => (∑ n, sizes k n)/R k) atTop (𝓝 (∑ n, c n)) := by
  have h := tendsto_finset_sum Finset.univ (fun n _ => hc n)
  simpa only [← Finset.sum_div] using h

theorem nativeSpeciesAspectRatio_limit (sizes : ℕ → Fin p → ℝ)
    (R : ℕ → ℝ) (hR : ∀ k, 0 < R k) (c : Fin p → ℝ)
    (hc : ∀ n, Tendsto (fun k => sizes k n/R k) atTop (𝓝 (c n)))
    (hpos : ∀ n, 0 < c n) (n : Fin p) :
    Tendsto (fun k => sizes k n/(∑ m, sizes k m)) atTop (𝓝 (c n/(∑ m, c m))) := by
  have hsum : 0 < ∑ m, c m := Finset.sum_pos'
    (fun m _ => (hpos m).le) ⟨n,Finset.mem_univ _,hpos n⟩
  have h := (hc n).div (nativeTotalAspectRatio_limit sizes R c hc) (ne_of_gt hsum)
  have he (k : ℕ) : (sizes k n/R k)/((∑ m, sizes k m)/R k) = sizes k n/(∑ m, sizes k m) := by
    have hR0 : R k ≠ 0 := ne_of_gt (hR k)
    by_cases hs : (∑ m, sizes k m) = 0
    · simp only [hs,zero_div,div_zero]
    · field_simp [hR0,hs]
  change Tendsto (fun k => (sizes k n/R k)/((∑ m, sizes k m)/R k)) atTop
    (𝓝 (c n/(∑ m, c m))) at h
  simpa only [he] using h

theorem nativeSourceInteractionScale_aspect_limit
    (sizes : ℕ → Fin p → ℝ) (R : ℕ → ℝ)
    (ν : ℝ) (c : Fin p → ℝ)
    (hc : ∀ n, Tendsto (fun k => sizes k n/R k) atTop (𝓝 (c n))) :
    Tendsto (fun k => nativeSourceInteractionScale p (∑ n, sizes k n) (ν*(R k)^(p-1)))
      atTop (𝓝 (nativeSourceInteractionScale p (∑ n, c n) ν)) := by
  have h := (continuous_nativeSourceInteractionScale p ν).continuousAt.tendsto.comp
    (nativeTotalAspectRatio_limit sizes R c hc)
  simpa only [nativeSourceInteractionScale_reference p _ _ _] using h

theorem nativeFixedScaleRatio_limit
    (sizes : ℕ → Fin p → ℝ) (R : ℕ → ℝ)
    (ν : ℝ) (hν : 0 < ν) (c : Fin p → ℝ)
    (hc : ∀ n, Tendsto (fun k => sizes k n/R k) atTop (𝓝 (c n)))
    (hpos : ∀ n, 0 < c n) (n : Fin p) :
    Tendsto (fun k => nativeSourceInteractionScale p (∑ m, c m) ν /
      nativeSourceInteractionScale p (∑ m, sizes k m) (ν*(R k)^(p-1))) atTop (𝓝 1) := by
  have hsum : 0 < ∑ m, c m := Finset.sum_pos'
    (fun m _ => (hpos m).le) ⟨n,Finset.mem_univ _,hpos n⟩
  have hg := ne_of_gt (nativeSourceInteractionScale_pos p _ ν hsum hν)
  simpa only [div_self hg] using
    (show Tendsto (fun _ : ℕ => nativeSourceInteractionScale p (∑ m, c m) ν) atTop
      (𝓝 (nativeSourceInteractionScale p (∑ m, c m) ν)) from tendsto_const_nhds).div
    (nativeSourceInteractionScale_aspect_limit sizes R ν c hc) hg

end Ratios
end AmpLean
