import AmpLean.GaussianAdaptive

/-!
Restriction to an event measurable in the current history preserves its
conditional kernel. A Gaussian update valid on such an event gives an exact
good-event contribution and a remainder of precisely the omitted mass.
This does not assert that source query Grams satisfy the required bounds.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace AmpLean

/-- Restricting the history marginal restricts only the history coordinate of
the joint law, leaving the conditional kernel unchanged. -/
theorem history_restrict_compProd {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) [IsFiniteMeasure ν] (κ : Kernel Θ X) [IsMarkovKernel κ]
    (E : Set Θ) (hE : MeasurableSet E) :
    (ν.restrict E) ⊗ₘ κ = (ν ⊗ₘ κ).restrict (Prod.fst ⁻¹' E) := by
  have hk : Kernel.restrict (Kernel.const Unit ν) hE = Kernel.const Unit (ν.restrict E) := by
    apply Kernel.ext
    intro u
    rw [Kernel.restrict_apply, Kernel.const_apply, Kernel.const_apply]
  have h := congrArg (fun k : Kernel Unit (Θ × X) => k ())
    (Kernel.compProd_restrict_left (κ := Kernel.const Unit ν)
      (η := Kernel.prodMkLeft Unit κ) hE)
  dsimp only at h
  rw [hk, Kernel.restrict_apply] at h
  simpa only [Measure.compProd, Set.prod_univ] using h

/-- A history-measurable event can be imposed on a joint-law invariant without
assuming independence between that event and the remaining vector. -/
theorem history_restricted_joint_law {Ω Θ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (history : Ω → Θ) (Xv : Ω → X) (hh : Measurable history) (hX : Measurable Xv)
    (κ : Kernel Θ X) [IsMarkovKernel κ]
    (hlaw : μ.map (fun ω => (history ω, Xv ω)) = ν ⊗ₘ κ)
    (E : Set Θ) (hE : MeasurableSet E) :
    (μ.restrict (history ⁻¹' E)).map (fun ω => (history ω, Xv ω)) =
      (ν.restrict E) ⊗ₘ κ := by
  rw [history_restrict_compProd ν κ E hE, ← hlaw,
    Measure.restrict_map (hh.prodMk hX) (measurable_fst hE)]
  rfl

/-- One Gaussian update under the unnormalized law restricted to a good
history event. No invertibility condition is imposed outside that event. -/
theorem gaussian_localized_joint_step {Ω Θ D R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (history : Ω → Θ) (X : Ω → D → ℝ) (hh : Measurable history) (hX : Measurable X)
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (hlaw : μ.map (fun ω => (history ω, X ω)) = ν ⊗ₘ affineGaussianKernel m B hm hB)
    (E : Set Θ) (hE : MeasurableSet E)
    (hgood : ∀ θ ∈ E, IsUnit ((A θ * B θ) * (A θ * B θ).transpose)) :
    (μ.restrict (history ⁻¹' E)).map
      (fun ω => ((history ω, (A (history ω)).mulVec (X ω)), X ω)) =
        ((ν.restrict E) ⊗ₘ gaussianResponseKernel m B A hm hB hA) ⊗ₘ
          gaussianUpdateKernel m B A hm hB hA := by
  have hlocal := history_restricted_joint_law μ ν history X hh hX
    (affineGaussianKernel m B hm hB) hlaw E hE
  have hgood' : ∀ᵐ θ ∂ν.restrict E,
      IsUnit ((A θ * B θ) * (A θ * B θ).transpose) := by
    filter_upwards [ae_restrict_mem hE] with θ hθ
    exact hgood θ hθ
  have hj := gaussian_adaptive_joint_step (ν.restrict E) m B A hm hB hA hgood'
  rw [← hlocal, Measure.map_map
    ((measurable_fst.prodMk (measurable_historyLinearObservation A hA)).prodMk measurable_snd)
    (hh.prodMk hX)] at hj
  exact hj

/-- The regular conditional law is valid under restriction to the current
good history event, without renormalizing or requiring positive event mass. -/
theorem gaussian_localized_conditioning {Ω Θ D R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (history : Ω → Θ) (X : Ω → D → ℝ) (hh : Measurable history) (hX : Measurable X)
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (hlaw : μ.map (fun ω => (history ω, X ω)) = ν ⊗ₘ affineGaussianKernel m B hm hB)
    (E : Set Θ) (hE : MeasurableSet E)
    (hgood : ∀ θ ∈ E, IsUnit ((A θ * B θ) * (A θ * B θ).transpose)) :
    ∀ᵐ θz ∂(μ.restrict (history ⁻¹' E)).map
        (fun ω => (history ω, (A (history ω)).mulVec (X ω))),
      condDistrib X (fun ω => (history ω, (A (history ω)).mulVec (X ω)))
        (μ.restrict (history ⁻¹' E)) θz = gaussianUpdateKernel m B A hm hB hA θz := by
  apply gaussian_adaptive_conditioning_of_joint_law (μ.restrict (history ⁻¹' E))
    (ν.restrict E) history X hh hX m B A hm hB hA
    (history_restricted_joint_law μ ν history X hh hX _ hlaw E hE)
  filter_upwards [ae_restrict_mem hE] with θ hθ
  exact hgood θ hθ

/-- A measurable history event splits the law of any measurable output into
its good-event and bad-event contributions. -/
theorem history_event_output_decomposition {Ω Θ Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Ω) (history : Ω → Θ) (hh : Measurable history)
    (F : Ω → Y) (hF : Measurable F) (E : Set Θ) (hE : MeasurableSet E) :
    μ.map F = (μ.restrict (history ⁻¹' E)).map F +
      (μ.restrict (history ⁻¹' Eᶜ)).map F := by
  rw [← Measure.map_add _ _ hF]
  congr 1
  simpa only [Set.preimage_compl] using (Measure.restrict_add_restrict_compl (hh hE)).symm

/-- The bad-event output law has total mass equal to the bad history probability. -/
theorem history_bad_event_mass {Ω Θ Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Ω) (history : Ω → Θ) (hh : Measurable history)
    (F : Ω → Y) (hF : Measurable F) (E : Set Θ) (hE : MeasurableSet E) :
    ((μ.restrict (history ⁻¹' Eᶜ)).map F) Set.univ = (μ.map history) Eᶜ := by
  rw [Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.map_apply hh hE.compl]

/-- Outside the good history event, the error in the probability of any output
event is bounded by the omitted history mass. -/
theorem history_event_output_bound {Ω Θ Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Ω) (history : Ω → Θ) (hh : Measurable history)
    (F : Ω → Y) (hF : Measurable F) (E : Set Θ) (hE : MeasurableSet E) (s : Set Y) :
    μ.map F s ≤ (μ.restrict (history ⁻¹' E)).map F s + (μ.map history) Eᶜ := by
  rw [history_event_output_decomposition μ history hh F hF E hE, Measure.add_apply]
  exact add_le_add_left
    ((measure_mono (Set.subset_univ s)).trans_eq
      (history_bad_event_mass μ history hh F hF E hE)) _

end AmpLean
