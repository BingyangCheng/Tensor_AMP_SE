import AmpLean.ProbabilityContinuity

/-! Scalar domination and localization for probability limits. Measures and
sample spaces may vary with the ambient dimension. No independence is needed. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem probabilityLimit_zero_of_nonneg_le {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)] (X Y : (n : ℕ) → Ω n → ℝ)
    (hX : ∀ n ω, 0 ≤ X n ω) (hXY : ∀ n ω, X n ω ≤ Y n ω)
    (hY : ProbabilityLimit μ Y 0) : ProbabilityLimit μ X 0 := by
  intro ε hε
  apply squeeze_zero (fun n => measureReal_nonneg) _ (hY ε hε)
  intro n
  apply measureReal_mono
  · intro ω hω
    have hx : ε ≤ X n ω := by
      simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hX n ω)] using hω
    simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] using
      le_trans (le_trans hx (hXY n ω)) (le_abs_self (Y n ω))
  · finiteness

theorem probabilityLimit_zero_of_local_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)] (X Y : (n : ℕ) → Ω n → ℝ)
    (G : (n : ℕ) → Set (Ω n)) (hX : ∀ n ω, 0 ≤ X n ω)
    (hXY : ∀ n ω, ω ∈ G n → X n ω ≤ Y n ω)
    (hY : ProbabilityLimit μ Y 0)
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit μ X 0 := by
  intro ε hε
  apply squeeze_zero (fun n => measureReal_nonneg) _
    (show Tendsto (fun n => (μ n).real {ω | ε ≤ dist (Y n ω) 0} +
      (μ n).real (G n)ᶜ) atTop (𝓝 0) from by simpa using (hY ε hε).add hbad)
  intro n
  apply le_trans (measureReal_mono (μ := μ n) (show
    {ω | ε ≤ dist (X n ω) 0} ⊆ {ω | ε ≤ dist (Y n ω) 0} ∪ (G n)ᶜ from by
      intro ω hω
      by_cases hg : ω ∈ G n
      · left
        have hx : ε ≤ X n ω := by
          simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hX n ω)] using hω
        simpa only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] using
          le_trans (le_trans hx (hXY n ω hg)) (le_abs_self (Y n ω))
      · exact Or.inr hg)) (measureReal_union_le _ _)

theorem probabilityLimit_zero_const_mul {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)] (X : (n : ℕ) → Ω n → ℝ)
    (hX : ProbabilityLimit μ X 0) (c : ℝ) :
    ProbabilityLimit μ (fun n ω => c * X n ω) 0 := by
  simpa only [mul_zero] using
    probabilityLimit_continuousAt μ X 0 hX (fun x => c * x) (by fun_prop)

theorem probability_vanishing_complement_inter {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)] (G H : (n : ℕ) → Set (Ω n))
    (hG : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0))
    (hH : Tendsto (fun n => (μ n).real (H n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (G n ∩ H n)ᶜ) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => measureReal_nonneg) _ (by simpa using hG.add hH)
  intro n
  rw [Set.compl_inter]
  exact measureReal_union_le _ _

end AmpLean
