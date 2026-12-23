import AmpLean.GaussianHistory
import AmpLean.GaussianLocalization

/-!
Finite causal conditioning restricted before each observation to a measurable
good-history event. The restricted laws are not renormalized: their total mass
records the probability of surviving all checks. The lost masses telescope.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace AmpLean

section StoppedHistories
variable {Θ D R : Type} [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
variable (A : (t : ℕ) → GaussianHistory Θ R t → Matrix R D ℝ)
    (hA : ∀ t, Measurable (A t))
    (E : (t : ℕ) → Set (GaussianHistory Θ R t))

/-- Subprobability law of histories surviving the checks before t responses. -/
noncomputable def gaussianStoppedHistoryLaw (ν : Measure Θ) :
    (t : ℕ) → Measure (GaussianHistory Θ R t)
  | 0 => ν
  | t + 1 => (gaussianStoppedHistoryLaw ν t).restrict (E t) ⊗ₘ
      (gaussianHistoryBelief A hA t).response (A t) (hA t)

instance gaussianStoppedHistoryLawFinite (ν : Measure Θ) [IsFiniteMeasure ν] :
    (t : ℕ) → IsFiniteMeasure (gaussianStoppedHistoryLaw A hA E ν t)
  | 0 => inferInstanceAs (IsFiniteMeasure ν)
  | t + 1 => by
      letI := gaussianStoppedHistoryLawFinite ν t
      change IsFiniteMeasure ((gaussianStoppedHistoryLaw A hA E ν t).restrict (E t) ⊗ₘ _)
      infer_instance

/-- The original probability space restricted to the checks already passed.
No new Gaussian vectors are sampled by this construction. -/
noncomputable def gaussianSurvivingMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e : Ω → Θ) (G : Ω → D → ℝ) : ℕ → Measure Ω
  | 0 => μ
  | t + 1 => (gaussianSurvivingMeasure μ e G t).restrict
      (gaussianObservedHistory A e G t ⁻¹' E t)

instance gaussianSurvivingMeasureFinite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (e : Ω → Θ) (G : Ω → D → ℝ) :
    (t : ℕ) → IsFiniteMeasure (gaussianSurvivingMeasure A E μ e G t)
  | 0 => inferInstanceAs (IsFiniteMeasure μ)
  | t + 1 => by
      letI := gaussianSurvivingMeasureFinite μ e G t
      change IsFiniteMeasure ((gaussianSurvivingMeasure A E μ e G t).restrict _)
      infer_instance

/-- Actual surviving paths have the recursively constructed conditional
Gaussian joint law. Invertibility is needed only on the chosen history events. -/
theorem gaussian_stopped_history_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ) (hE : ∀ t, MeasurableSet (E t))
    (hgood : ∀ t < T, ∀ θ ∈ E t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    (gaussianSurvivingMeasure A E μ e G T).map
        (fun ω => (gaussianObservedHistory A e G T ω, G ω)) =
      gaussianStoppedHistoryLaw A hA E (μ.map e) T ⊗ₘ
        (gaussianHistoryBelief A hA T).kernel := by
  induction T with
  | zero => exact gaussian_independent_covariate_start μ e G he hG hnoise hind
  | succ T ih =>
      have hprev := ih (fun t ht => hgood t (Nat.lt_trans ht (Nat.lt_succ_self T)))
      exact gaussian_localized_joint_step (gaussianSurvivingMeasure A E μ e G T)
        (gaussianStoppedHistoryLaw A hA E (μ.map e) T)
        (gaussianObservedHistory A e G T) G
        (measurable_gaussianObservedHistory A hA e G he hG T) hG
        (gaussianHistoryBelief A hA T).mean (gaussianHistoryBelief A hA T).factor (A T)
        (gaussianHistoryBelief A hA T).measurable_mean
        (gaussianHistoryBelief A hA T).measurable_factor (hA T)
        hprev (E T) (hE T) (hgood T (Nat.lt_succ_self T))

/-- The actual surviving-history marginal equals the recursive subprobability law. -/
theorem gaussian_stopped_history_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ) (hE : ∀ t, MeasurableSet (E t))
    (hgood : ∀ t < T, ∀ θ ∈ E t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    (gaussianSurvivingMeasure A E μ e G T).map (gaussianObservedHistory A e G T) =
      gaussianStoppedHistoryLaw A hA E (μ.map e) T := by
  have hf := congrArg Measure.fst
    (gaussian_stopped_history_joint_law A hA E μ e G he hG hnoise hind T hE hgood)
  rw [Measure.fst_compProd] at hf
  simpa only [Measure.fst, Measure.map_map measurable_fst
    ((measurable_gaussianObservedHistory A hA e G he hG T).prodMk hG), Function.comp_def] using hf

/-- Regular conditional law on the paths surviving all earlier checks. -/
theorem gaussian_stopped_history_conditioning {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ) (hE : ∀ t, MeasurableSet (E t))
    (hgood : ∀ t < T, ∀ θ ∈ E t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    ∀ᵐ θ ∂(gaussianSurvivingMeasure A E μ e G T).map (gaussianObservedHistory A e G T),
      condDistrib G (gaussianObservedHistory A e G T) (gaussianSurvivingMeasure A E μ e G T) θ =
        (gaussianHistoryBelief A hA T).kernel θ := by
  have hj := gaussian_stopped_history_joint_law A hA E μ e G he hG hnoise hind T hE hgood
  have hh := gaussian_stopped_history_law A hA E μ e G he hG hnoise hind T hE hgood
  have hc := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_gaussianObservedHistory A hA e G he hG T) hG
    (gaussianHistoryBelief A hA T).kernel (by rw [hh]; exact hj)
  filter_upwards [hc] with θ hθ
  exact hθ.symm

/-- Surviving mass plus the sum of discarded masses equals the initial mass.
This is an exact finite-horizon identity, not an asymptotic assumption. -/
theorem gaussian_stopped_mass_accounting (ν : Measure Θ) [IsFiniteMeasure ν]
    (hE : ∀ t, MeasurableSet (E t)) (T : ℕ) :
    gaussianStoppedHistoryLaw A hA E ν T Set.univ +
      ∑ t ∈ Finset.range T, gaussianStoppedHistoryLaw A hA E ν t (E t)ᶜ = ν Set.univ := by
  induction T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]; rfl
  | succ T ih =>
      have hsplit : gaussianStoppedHistoryLaw A hA E ν T (E T) +
          gaussianStoppedHistoryLaw A hA E ν T (E T)ᶜ =
            gaussianStoppedHistoryLaw A hA E ν T Set.univ :=
        measure_add_measure_compl (hE T)
      change ((gaussianStoppedHistoryLaw A hA E ν T).restrict (E T) ⊗ₘ
        (gaussianHistoryBelief A hA T).response (A T) (hA T)) Set.univ + _ = _
      rw [Measure.compProd_apply_univ, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Finset.sum_range_succ]
      calc
        _ = (gaussianStoppedHistoryLaw A hA E ν T (E T) +
          gaussianStoppedHistoryLaw A hA E ν T (E T)ᶜ) +
            ∑ t ∈ Finset.range T, gaussianStoppedHistoryLaw A hA E ν t (E t)ᶜ := by
              rw [add_comm (∑ t ∈ Finset.range T, gaussianStoppedHistoryLaw A hA E ν t (E t)ᶜ)
                (gaussianStoppedHistoryLaw A hA E ν T (E T)ᶜ), ← add_assoc]
        _ = ν Set.univ := by rw [hsplit]; exact ih

end StoppedHistories

end AmpLean
