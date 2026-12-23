import AmpLean.GaussianHistory

/-! Invertible measurable conversion between raw and corrected response
histories when each correction is determined by earlier corrected responses
and the external covariates. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

section Corrections
variable {Θ R : Type}
variable (c : (t : ℕ) → GaussianHistory Θ R t → R → ℝ)

noncomputable def rawToCorrected : (t : ℕ) → GaussianHistory Θ R t → GaussianHistory Θ R t
  | 0 => id
  | t + 1 => fun θz => (rawToCorrected t θz.1, θz.2 - c t (rawToCorrected t θz.1))

noncomputable def correctedToRaw : (t : ℕ) → GaussianHistory Θ R t → GaussianHistory Θ R t
  | 0 => id
  | t + 1 => fun θw => (correctedToRaw t θw.1, θw.2 + c t θw.1)

theorem correctedToRaw_rawToCorrected (t : ℕ) (θ : GaussianHistory Θ R t) :
    correctedToRaw c t (rawToCorrected c t θ) = θ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (correctedToRaw c t (rawToCorrected c t θ.1),
        θ.2 - c t (rawToCorrected c t θ.1) + c t (rawToCorrected c t θ.1)) = θ
      rw [ih, sub_add_cancel]
      rfl

theorem rawToCorrected_correctedToRaw (t : ℕ) (θ : GaussianHistory Θ R t) :
    rawToCorrected c t (correctedToRaw c t θ) = θ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (rawToCorrected c t (correctedToRaw c t θ.1),
        θ.2 + c t θ.1 - c t (rawToCorrected c t (correctedToRaw c t θ.1))) = θ
      rw [ih, add_sub_cancel_right]
      rfl

variable [MeasurableSpace Θ]

theorem measurable_rawToCorrected (hc : ∀ t, Measurable (c t)) (t : ℕ) :
    Measurable (rawToCorrected c t) := by
  induction t with
  | zero => exact measurable_id
  | succ t ih =>
      exact (ih.comp measurable_fst).prodMk
        (measurable_snd.sub ((hc t).comp (ih.comp measurable_fst)))

theorem measurable_correctedToRaw (hc : ∀ t, Measurable (c t)) (t : ℕ) :
    Measurable (correctedToRaw c t) := by
  induction t with
  | zero => exact measurable_id
  | succ t ih =>
      exact (ih.comp measurable_fst).prodMk (measurable_snd.add ((hc t).comp measurable_fst))

/-- The triangular correction is a measurable bijection of finite histories. -/
noncomputable def historyCorrectionEquiv (hc : ∀ t, Measurable (c t)) (t : ℕ) :
    GaussianHistory Θ R t ≃ᵐ GaussianHistory Θ R t where
  toFun := rawToCorrected c t
  invFun := correctedToRaw c t
  left_inv := correctedToRaw_rawToCorrected c t
  right_inv := rawToCorrected_correctedToRaw c t
  measurable_toFun := measurable_rawToCorrected c hc t
  measurable_invFun := measurable_correctedToRaw c hc t

/-- Raw and corrected histories generate exactly the same sigma-field. -/
theorem history_correction_same_information {Ω : Type*}
    (hc : ∀ t, Measurable (c t)) (t : ℕ) (H : Ω → GaussianHistory Θ R t) :
    MeasurableSpace.comap (rawToCorrected c t ∘ H) inferInstance =
      MeasurableSpace.comap H inferInstance := by
  rw [← MeasurableSpace.comap_comp]
  exact congrArg (MeasurableSpace.comap H)
    (historyCorrectionEquiv c hc t).measurableEmbedding.comap_eq

end Corrections

section CorrectedQueries
variable {Θ D R : Type} [Fintype D]
variable (A : (t : ℕ) → GaussianHistory Θ R t → Matrix R D ℝ)
    (c : (t : ℕ) → GaussianHistory Θ R t → R → ℝ)

/-- Express a query chosen from corrected history as a function of raw history. -/
noncomputable def correctedHistoryQuery :
    (t : ℕ) → GaussianHistory Θ R t → Matrix R D ℝ :=
  fun t θ => A t (rawToCorrected c t θ)

omit [Fintype D] in
theorem measurable_correctedHistoryQuery [MeasurableSpace Θ]
    (hA : ∀ t, Measurable (A t)) (hc : ∀ t, Measurable (c t)) (t : ℕ) :
    Measurable (correctedHistoryQuery A c t) :=
  (hA t).comp (measurable_rawToCorrected c hc t)

/-- After transforming the raw observations, the next corrected response is
exactly the new query response minus the correction computed from past history. -/
theorem corrected_history_update {Ω : Type*} (e : Ω → Θ) (G : Ω → D → ℝ)
    (t : ℕ) (ω : Ω) :
    rawToCorrected c (t + 1) (gaussianObservedHistory (correctedHistoryQuery A c) e G (t + 1) ω) =
      (rawToCorrected c t (gaussianObservedHistory (correctedHistoryQuery A c) e G t ω),
        (A t (rawToCorrected c t (gaussianObservedHistory (correctedHistoryQuery A c) e G t ω))).mulVec
          (G ω) - c t (rawToCorrected c t (gaussianObservedHistory (correctedHistoryQuery A c) e G t ω))) :=
  rfl

end CorrectedQueries

end AmpLean
