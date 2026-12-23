import AmpLean.SourceMomentContinuity
import AmpLean.ProbabilityContinuity

/-! Transfer of converging overlap histories through the actual source Schur
formula. The overlap probability limit remains an induction hypothesis. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000
section SourceMomentProbability
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem sourceMoment_units_nhds {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    {V | ∀ s, IsUnit (sourceMomentKernel γ V s)} ∈ 𝓝 Q := by
  have hs (s : S) : ∀ᶠ V in 𝓝 Q, IsUnit (sourceMomentKernel γ V s) := by
    have hd : (sourceMomentKernel γ Q s).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (hK s)).ne_zero
    filter_upwards [(continuous_sourceMomentKernel γ s).matrix_det.continuousAt.eventually_ne hd]
      with V hV
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hV)
  exact Filter.eventually_all.mpr hs

theorem sourceMoment_inverse_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Qn : (n : ℕ) → Ω n → Option R → Option R → S → ℝ)
    (Q : Option R → Option R → S → ℝ) (hQ : ProbabilityLimit μ Qn Q)
    (γ : (Fin p → S) → ℝ) (s : S) (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit (E := R → R → ℝ) μ
      (fun n ω => ((sourceMomentKernel γ (Qn n ω) s)⁻¹ : Matrix R R ℝ))
      ((sourceMomentKernel γ Q s)⁻¹ : Matrix R R ℝ) := by
  exact probabilityLimit_continuousAt (F := R → R → ℝ) μ Qn Q hQ
    (fun V => ((sourceMomentKernel γ V s)⁻¹ : Matrix R R ℝ))
    (continuousAt_sourceMomentInverse γ Q s hK)

theorem sourceMoment_regression_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Qn : (n : ℕ) → Ω n → Option R → Option R → S → ℝ)
    (Q : Option R → Option R → S → ℝ) (hQ : ProbabilityLimit μ Qn Q)
    (γ : (Fin p → S) → ℝ) (s : S) (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => sourceMomentRegression γ (Qn n ω) s)
      (sourceMomentRegression γ Q s) :=
  probabilityLimit_continuousAt μ Qn Q hQ
    (fun V => sourceMomentRegression γ V s) (continuousAt_sourceMomentRegression γ Q s hK)

theorem sourceMoment_variance_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Qn : (n : ℕ) → Ω n → Option R → Option R → S → ℝ)
    (Q : Option R → Option R → S → ℝ) (hQ : ProbabilityLimit μ Qn Q)
    (γ : (Fin p → S) → ℝ) (s : S) (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => sourceMomentVariance γ (Qn n ω) s)
      (sourceMomentVariance γ Q s) :=
  probabilityLimit_continuousAt μ Qn Q hQ
    (fun V => sourceMomentVariance γ V s) (continuousAt_sourceMomentVariance γ Q s hK)

theorem sourceMoment_stdDev_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Qn : (n : ℕ) → Ω n → Option R → Option R → S → ℝ)
    (Q : Option R → Option R → S → ℝ) (hQ : ProbabilityLimit μ Qn Q)
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => fun s => Real.sqrt (sourceMomentVariance γ (Qn n ω) s))
      (fun s => Real.sqrt (sourceMomentVariance γ Q s)) :=
  probabilityLimit_continuousAt μ Qn Q hQ
    (fun V => fun s => Real.sqrt (sourceMomentVariance γ V s))
    (continuousAt_sourceMomentStdDev γ Q hK)

theorem sourceMoment_singular_probability_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Qn : (n : ℕ) → Ω n → Option R → Option R → S → ℝ)
    (Q : Option R → Option R → S → ℝ) (hQ : ProbabilityLimit μ Qn Q)
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    Tendsto (fun n => (μ n).real {ω | ¬ ∀ s, IsUnit (sourceMomentKernel γ (Qn n ω) s)})
      atTop (𝓝 0) :=
  probabilityLimit_bad_neighborhood μ Qn Q hQ _ (sourceMoment_units_nhds γ Q hK)

/-- Finite proportions are retained: the moments entering the polynomial are
the weighted overlaps, not the unweighted within-species empirical averages. -/
theorem sourceInnovationVariance_normalized_moments {D : Type*}
    [Fintype D] [DecidableEq D] {p : ℕ} (σ : D → S)
    (F : Matrix D (Option R) ℝ) (γ : (Fin p → S) → ℝ)
    (hs : ∀ s, 0 < sourceSpeciesSize σ s) :
    sourceInnovationVariance σ (fun r i => normalizedQueryMatrix F i r) γ =
      sourceMomentVariance γ (fun r t s => sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s) := by
  rw [sourceInnovationVariance_eq_moments]
  apply congrArg (sourceMomentVariance γ)
  funext r t s
  exact speciesQueryOverlap_normalized σ F r t s (hs s)

theorem finite_source_stdDev_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    {p : ℕ} (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (F : (n : ℕ) → Ω n → Matrix (D n) (Option R) ℝ)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit μ (fun n ω => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n ω) i r)) Q)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => fun s => Real.sqrt
      (sourceInnovationVariance (σ n) (fun r i => normalizedQueryMatrix (F n ω) i r) γ s))
      (fun s => Real.sqrt (sourceMomentVariance γ Q s)) := by
  simpa only [sourceInnovationVariance_eq_moments] using
    sourceMoment_stdDev_probability_limit μ _ Q hQ γ hK

end SourceMomentProbability
end AmpLean
