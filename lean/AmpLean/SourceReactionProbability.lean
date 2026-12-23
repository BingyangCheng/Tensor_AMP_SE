import AmpLean.SourceReactionEnergy
import AmpLean.ProbabilityDomination

/-! Conditional probability control of the actual reaction-vector error,
including a stack of past reactions. Query tightness follows from the same
joint moment limit rather than an additional hypothesis. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 800000
section ReactionProbability
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem sourceReactionErrorControl_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Zn : (n : ℕ) → Ω n → (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ))
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ Zn (Q,C)) (γ : (Fin p → S) → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ
      (fun n ω => sourceReactionErrorControl γ (Zn n ω) (sourceMomentReaction γ Q C)) 0 := by
  have h := probabilityLimit_continuousAt μ Zn (Q,C) hZ
    (fun Z => sourceReactionErrorControl γ Z (sourceMomentReaction γ Q C))
    (continuousAt_sourceReactionErrorControl γ Q C hK _)
  simpa only [sourceReactionErrorControl_zero] using h

theorem sourceReactionVector_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (q : (n : ℕ) → Ω n → Option R → D n → ℝ)
    (w : (n : ℕ) → Ω n → R × D n → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))) (Q,C))
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) (l : Option R) :
    ProbabilityLimit μ (fun n ω => ∑ i : D n,
      (sourceReactionVector (σ n) (q n ω)
        (sourceMomentReaction γ (speciesQueryOverlap (σ n) (q n ω))
          (sourceFieldCross (σ n) (q n ω) (w n ω))) l i -
        sourceReactionVector (σ n) (q n ω) (sourceMomentReaction γ Q C) l i)^2) 0 := by
  apply probabilityLimit_zero_of_nonneg_le μ _
    (fun n ω => sourceReactionErrorControl γ
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))
      (sourceMomentReaction γ Q C))
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω
    exact sourceReactionVector_moment_bound (σ n) (q n ω) _ _ l
  · exact sourceReactionErrorControl_probability_limit μ _ Q C hZ γ hK

theorem sourceReactionStack_probability_limit {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S) (q : (n : ℕ) → Ω n → Option R → D n → ℝ)
    (w : (n : ℕ) → Ω n → R × D n → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))) (Q,C))
    (γ : (Fin p → S) → ℝ) (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => ∑ li : R × D n,
      (sourceReactionVector (σ n) (q n ω)
        (sourceMomentReaction γ (speciesQueryOverlap (σ n) (q n ω))
          (sourceFieldCross (σ n) (q n ω) (w n ω))) (some li.1) li.2 -
        sourceReactionVector (σ n) (q n ω) (sourceMomentReaction γ Q C) (some li.1) li.2)^2) 0 := by
  apply probabilityLimit_zero_of_nonneg_le μ _
    (fun n ω => (Fintype.card R : ℝ) * sourceReactionErrorControl γ
      (speciesQueryOverlap (σ n) (q n ω),sourceFieldCross (σ n) (q n ω) (w n ω))
      (sourceMomentReaction γ Q C))
  · intro n ω
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n ω
    exact sourceReactionStack_moment_bound (σ n) (q n ω) _ _
  · exact probabilityLimit_zero_const_mul μ _
      (sourceReactionErrorControl_probability_limit μ _ Q C hZ γ hK) _

end ReactionProbability
end AmpLean
