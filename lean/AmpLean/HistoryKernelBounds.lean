import AmpLean.GaussianLocalization

/-! Integrating conditional probability bounds over a history law. A pointwise
bound on a measurable good event contributes its conditional error plus the
bad-event probability. No vanishing-bad-event assertion is made here. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AmpLean

theorem history_kernel_event_bound {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (κ : Kernel Θ X) [IsMarkovKernel κ]
    (E : Set Θ) (hE : MeasurableSet E) (s : Set (Θ × X)) (hs : MeasurableSet s)
    (c : ℝ≥0∞) (hgood : ∀ θ ∈ E, κ θ {x | (θ, x) ∈ s} ≤ c) :
    (ν ⊗ₘ κ) s ≤ c + ν Eᶜ := by
  rw [Measure.compProd_apply hs, ← lintegral_add_compl _ hE]
  have hg : (∫⁻ θ in E, κ θ {x | (θ, x) ∈ s} ∂ν) ≤ c := by
    calc
      _ ≤ ∫⁻ _ in E, c ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hE] with θ hθ
        exact hgood θ hθ
      _ = c * ν E := by simp
      _ ≤ c * 1 := mul_le_mul_left' (prob_le_one) c
      _ = c := mul_one c
  have hb : (∫⁻ θ in Eᶜ, κ θ {x | (θ, x) ∈ s} ∂ν) ≤ ν Eᶜ := by
    calc
      _ ≤ ∫⁻ _ in Eᶜ, (1 : ℝ≥0∞) ∂ν := lintegral_mono (fun _ => prob_le_one)
      _ = ν Eᶜ := by simp
  exact add_le_add hg hb

/-- Real-valued version, with both probability measures finite automatically. -/
theorem history_kernel_event_bound_real {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (κ : Kernel Θ X) [IsMarkovKernel κ]
    (E : Set Θ) (hE : MeasurableSet E) (s : Set (Θ × X)) (hs : MeasurableSet s)
    (c : ℝ) (hc : 0 ≤ c)
    (hgood : ∀ θ ∈ E, (κ θ).real {x | (θ, x) ∈ s} ≤ c) :
    (ν ⊗ₘ κ).real s ≤ c + ν.real Eᶜ := by
  have h := history_kernel_event_bound ν κ E hE s hs (ENNReal.ofReal c) (by
    intro θ hθ
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hgood θ hθ))
  have ht := ENNReal.toReal_mono (by finiteness) h
  simpa only [measureReal_def, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top ν Eᶜ),
    ENNReal.toReal_ofReal hc] using ht

theorem history_product_event_bound_real {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Set Θ) (hE : MeasurableSet E) (s : Set (Θ × X)) (hs : MeasurableSet s)
    (c : ℝ) (hc : 0 ≤ c) (hgood : ∀ θ ∈ E, μ.real {x | (θ, x) ∈ s} ≤ c) :
    (ν.prod μ).real s ≤ c + ν.real Eᶜ := by
  simpa only [Measure.compProd_const, Kernel.const_apply] using
    history_kernel_event_bound_real ν (Kernel.const Θ μ) E hE s hs c hc hgood

end AmpLean
