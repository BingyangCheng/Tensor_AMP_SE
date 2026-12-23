import AmpLean.MeasurablePSDSqrt
import AmpLean.HistoryKernelBounds

/-! A measurable common-noise coupling for history-dependent covariance
matrices. The localization bound keeps the bad-history probability explicit. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

theorem gaussian_linear_image_eq_psd_sqrt {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq R]
    (B : Matrix R D ℝ) (A : Matrix R R ℝ) (hA : A.PosSemidef)
    (hcov : B * B.transpose = A) :
    (standardGaussianVector D).map B.mulVec =
      (standardGaussianVector R).map (totalPSDSqrt A).mulVec := by
  rw [totalPSDSqrt_of_posSemidef A hA]
  apply gaussian_linear_image_eq_of_covariance_eq
  have ht : hA.sqrt.transpose = hA.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef_sqrt.isHermitian
  rw [ht, hA.sqrt_mul_self, hcov]

noncomputable def psdHistoryPairSample {Θ D : Type*} [Fintype D] [DecidableEq D]
    (A B : Θ → Matrix D D ℝ) (θg : Θ × (D → ℝ)) : (D → ℝ) × (D → ℝ) :=
  ((totalPSDSqrt (A θg.1)).mulVec θg.2, (totalPSDSqrt (B θg.1)).mulVec θg.2)

theorem measurable_psdHistoryPairSample {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (A B : Θ → Matrix D D ℝ)
    (hA : Measurable A) (hB : Measurable B) : Measurable (psdHistoryPairSample A B) := by
  exact (measurable_varying_matrix_mulVec _ _
    (measurable_totalPSDSqrt.comp (hA.comp measurable_fst)) measurable_snd).prodMk
      (measurable_varying_matrix_mulVec _ _
        (measurable_totalPSDSqrt.comp (hB.comp measurable_fst)) measurable_snd)

noncomputable def psdHistoryCouplingKernel {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (A B : Θ → Matrix D D ℝ)
    (hA : Measurable A) (hB : Measurable B) : Kernel Θ ((D → ℝ) × (D → ℝ)) :=
  historyMapKernel (Kernel.const Θ (standardGaussianVector D))
    (psdHistoryPairSample A B) (measurable_psdHistoryPairSample A B hA hB)

instance {Θ D : Type*} [MeasurableSpace Θ] [Fintype D] [DecidableEq D]
    (A B : Θ → Matrix D D ℝ) (hA : Measurable A) (hB : Measurable B) :
    IsMarkovKernel (psdHistoryCouplingKernel A B hA hB) := by
  unfold psdHistoryCouplingKernel
  infer_instance

theorem psdHistoryCouplingKernel_apply {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (A B : Θ → Matrix D D ℝ)
    (hA : Measurable A) (hB : Measurable B) (θ : Θ) :
    psdHistoryCouplingKernel A B hA hB θ = (standardGaussianVector D).map
      (fun g => ((totalPSDSqrt (A θ)).mulVec g, (totalPSDSqrt (B θ)).mulVec g)) := by
  exact historyMapKernel_apply _ _ _ θ

theorem psdHistoryCouplingKernel_fst {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (A B : Θ → Matrix D D ℝ)
    (hA : Measurable A) (hB : Measurable B) :
    (psdHistoryCouplingKernel A B hA hB).map Prod.fst =
      affineGaussianKernel (fun _ => 0) (fun θ => totalPSDSqrt (A θ))
        measurable_const (measurable_totalPSDSqrt.comp hA) := by
  apply Kernel.ext
  intro θ
  rw [Kernel.map_apply _ measurable_fst, psdHistoryCouplingKernel_apply,
    affineGaussianKernel_apply, Measure.map_map measurable_fst
      ((measurable_matrix_mulVec _).prodMk (measurable_matrix_mulVec _))]
  simp only [Function.comp_def, zero_add]

theorem psdHistoryCouplingKernel_snd {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (A B : Θ → Matrix D D ℝ)
    (hA : Measurable A) (hB : Measurable B) :
    (psdHistoryCouplingKernel A B hA hB).map Prod.snd =
      affineGaussianKernel (fun _ => 0) (fun θ => totalPSDSqrt (B θ))
        measurable_const (measurable_totalPSDSqrt.comp hB) := by
  apply Kernel.ext
  intro θ
  rw [Kernel.map_apply _ measurable_snd, psdHistoryCouplingKernel_apply,
    affineGaussianKernel_apply, Measure.map_map measurable_snd
      ((measurable_matrix_mulVec _).prodMk (measurable_matrix_mulVec _))]
  simp only [Function.comp_def, zero_add]

/-- The Gaussian square-root estimate is integrated over arbitrary random
histories. It suffices to bound the Frobenius error on the good event. -/
theorem psd_history_coupling_tail {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (A B : Θ → Matrix D D ℝ) (hA : Measurable A) (hB : Measurable B)
    (E : Set Θ) (hE : MeasurableSet E) (C d ε : ℝ)
    (hC : 0 ≤ C) (hd : 0 < d) (hε : 0 < ε)
    (hgood : ∀ θ ∈ E, ∃ hPA : (A θ).PosSemidef, ∃ hPB : (B θ).PosSemidef,
      (∑ i, ∑ j, (hPA.sqrt i j - hPB.sqrt i j)^2) ≤ C) :
    (ν ⊗ₘ psdHistoryCouplingKernel A B hA hB).real
      {θxy | ε ≤ (∑ i, (θxy.2.1 i - θxy.2.2 i)^2) / d} ≤
        C / (d * ε) + ν.real Eᶜ := by
  have hs : MeasurableSet {θxy : Θ × ((D → ℝ) × (D → ℝ)) |
      ε ≤ (∑ i, (θxy.2.1 i - θxy.2.2 i)^2) / d} := by
    apply measurableSet_le measurable_const
    fun_prop
  apply history_kernel_event_bound_real ν _ E hE _ hs (C / (d * ε))
    (div_nonneg hC (mul_nonneg hd.le hε.le))
  intro θ hθ
  obtain ⟨hPA, hPB, he⟩ := hgood θ hθ
  have hs' : MeasurableSet {xy : (D → ℝ) × (D → ℝ) |
      ε ≤ (∑ i, (xy.1 i - xy.2 i)^2) / d} := by
    apply measurableSet_le measurable_const
    fun_prop
  rw [psdHistoryCouplingKernel_apply, measureReal_def]
  change (((standardGaussianVector D).map
    (fun g => ((totalPSDSqrt (A θ)).mulVec g, (totalPSDSqrt (B θ)).mulVec g)))
      {xy | ε ≤ (∑ i, (xy.1 i - xy.2 i)^2) / d}).toReal ≤ C / (d * ε)
  rw [Measure.map_apply ((measurable_matrix_mulVec _).prodMk (measurable_matrix_mulVec _)) hs']
  simp only [Set.preimage_setOf_eq, totalPSDSqrt_of_posSemidef _ hPA,
    totalPSDSqrt_of_posSemidef _ hPB]
  exact (psdGaussian_coupling_normalized_tail _ _ hPA hPB d ε hd hε).trans
    (div_le_div_of_nonneg_right he (mul_nonneg hd.le hε.le))

end AmpLean
