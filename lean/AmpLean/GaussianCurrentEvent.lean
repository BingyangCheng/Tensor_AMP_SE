import AmpLean.GaussianStoppedHistory

/-! Causal Gaussian conditioning on a current history event. When membership
in each event implies membership in the preceding event, the current event
already enforces every earlier check. The resulting joint law uses the actual
history marginal, not an independently postulated recursive law. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

section CurrentEvent
variable {Θ D R : Type} [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
variable (A : (t : ℕ) → GaussianHistory Θ R t → Matrix R D ℝ)
    (hA : ∀ t, Measurable (A t))
    (E : (t : ℕ) → Set (GaussianHistory Θ R t))

omit [MeasurableSpace Θ] [Fintype R] [DecidableEq D] [DecidableEq R] in
/-- A current event that implies all its immediate prefixes absorbs the
restrictions already made along the same observed trajectory. -/
theorem gaussian_surviving_restrict_current {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e : Ω → Θ) (G : Ω → D → ℝ)
    (hprefix : ∀ t (θ : GaussianHistory Θ R (t + 1)), θ ∈ E (t + 1) → θ.1 ∈ E t)
    (T : ℕ) :
    (gaussianSurvivingMeasure A E μ e G T).restrict
        (gaussianObservedHistory A e G T ⁻¹' E T) =
      μ.restrict (gaussianObservedHistory A e G T ⁻¹' E T) := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change ((gaussianSurvivingMeasure A E μ e G T).restrict
        (gaussianObservedHistory A e G T ⁻¹' E T)).restrict
          (gaussianObservedHistory A e G (T + 1) ⁻¹' E (T + 1)) = _
      rw [ih]
      apply Measure.restrict_restrict_of_subset
      intro ω hω
      exact hprefix T (gaussianObservedHistory A e G (T + 1) ω) hω

/-- The actual noise/history joint law on the current event follows from the
causal conditioning theorem and prefix closure of the events. -/
theorem gaussian_current_event_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ) (hE : ∀ t, MeasurableSet (E t))
    (hprefix : ∀ t (θ : GaussianHistory Θ R (t + 1)), θ ∈ E (t + 1) → θ.1 ∈ E t)
    (hgood : ∀ t < T, ∀ θ ∈ E t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    (μ.restrict (gaussianObservedHistory A e G T ⁻¹' E T)).map
        (fun ω => (gaussianObservedHistory A e G T ω, G ω)) =
      ((μ.map (gaussianObservedHistory A e G T)).restrict (E T)) ⊗ₘ
        (gaussianHistoryBelief A hA T).kernel := by
  have hh := measurable_gaussianObservedHistory A hA e G he hG T
  have hj := history_restricted_joint_law
    (gaussianSurvivingMeasure A E μ e G T)
    (gaussianStoppedHistoryLaw A hA E (μ.map e) T)
    (gaussianObservedHistory A e G T) G hh hG (gaussianHistoryBelief A hA T).kernel
    (gaussian_stopped_history_joint_law A hA E μ e G he hG hnoise hind T hE hgood)
    (E T) (hE T)
  rw [gaussian_surviving_restrict_current A E μ e G hprefix T] at hj
  have hm := congrArg Measure.fst hj
  rw [Measure.fst_compProd] at hm
  have hm' : ((μ.map (gaussianObservedHistory A e G T)).restrict (E T)) =
      (gaussianStoppedHistoryLaw A hA E (μ.map e) T).restrict (E T) := by
    rw [Measure.restrict_map hh (hE T)]
    simpa only [Measure.fst, Measure.map_map measurable_fst (hh.prodMk hG),
      Function.comp_def] using hm
  rw [← hm'] at hj
  exact hj

/-- Any measurable next field, including a history-dependent correction and
rescaling, can be read from the current-event posterior without losing its
joint dependence on the history. -/
theorem gaussian_current_event_output_law {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ) (hE : ∀ t, MeasurableSet (E t))
    (hprefix : ∀ t (θ : GaussianHistory Θ R (t + 1)), θ ∈ E (t + 1) → θ.1 ∈ E t)
    (hgood : ∀ t < T, ∀ θ ∈ E t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose))
    (F : GaussianHistory Θ R T × (D → ℝ) → Y) (hF : Measurable F) :
    (μ.restrict (gaussianObservedHistory A e G T ⁻¹' E T)).map
        (fun ω => (gaussianObservedHistory A e G T ω,
          F (gaussianObservedHistory A e G T ω, G ω))) =
      ((μ.map (gaussianObservedHistory A e G T)).restrict (E T)) ⊗ₘ
        historyMapKernel (gaussianHistoryBelief A hA T).kernel F hF := by
  rw [historyMapKernel_compProd, ← gaussian_current_event_joint_law A hA E
    μ e G he hG hnoise hind T hE hprefix hgood,
    Measure.map_map (measurable_fst.prodMk hF)
      ((measurable_gaussianObservedHistory A hA e G he hG T).prodMk hG)]
  rfl

end CurrentEvent
end AmpLean
