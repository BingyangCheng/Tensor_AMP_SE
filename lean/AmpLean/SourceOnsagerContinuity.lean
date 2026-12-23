import AmpLean.SourceOnsagerAlgebra
import AmpLean.SourceMomentProbability

/-! Joint convergence of weighted query overlaps and query/field cross
moments implies convergence of the finite-rank reaction coefficients.
The joint moment limit is an explicit row-law induction premise. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 800000
section OnsagerContinuity
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem continuousAt_sourceCrossRegression {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (v : S) (l : Option R) (hK : IsUnit (sourceMomentKernel γ Q v)) :
    ContinuousAt (fun Z : (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ) =>
      (sourceMomentKernel γ Z.1 v)⁻¹.mulVec (Z.2 v l)) (Q,C) := by
  have hi := ContinuousAt.comp
    (f := fun Z : (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ) => Z.1)
    (x := (Q,C)) (continuousAt_sourceMomentInverse γ Q v hK) continuous_fst.continuousAt
  have hc : ContinuousAt
      (fun Z : (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ) => Z.2 v l)
      (Q,C) := by fun_prop
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hi.prodMk hc)

theorem continuousAt_sourceMomentReaction {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ContinuousAt (fun Z : (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ) =>
      sourceMomentReaction γ Z.1 Z.2) (Q,C) := by
  apply continuousAt_pi.mpr
  intro l
  apply continuousAt_pi.mpr
  intro r
  apply continuousAt_pi.mpr
  intro s
  apply tendsto_finset_sum
  intro v hv
  have hh : Continuous (fun Z : (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ) =>
      speciesCovarianceHessian γ (Z.1 l (some r)) s v) := by
    unfold speciesCovarianceHessian
    fun_prop
  exact hh.continuousAt.mul
    ((continuous_apply r).continuousAt.comp (continuousAt_sourceCrossRegression γ Q C v l (hK v)))

theorem sourceCrossRegression_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Zn : (n : ℕ) → Ω n → (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ))
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ Zn (Q,C)) (γ : (Fin p → S) → ℝ)
    (v : S) (l : Option R) (hK : IsUnit (sourceMomentKernel γ Q v)) :
    ProbabilityLimit μ
      (fun n ω => (sourceMomentKernel γ (Zn n ω).1 v)⁻¹.mulVec ((Zn n ω).2 v l))
      ((sourceMomentKernel γ Q v)⁻¹.mulVec (C v l)) :=
  probabilityLimit_continuousAt μ Zn (Q,C) hZ
    (fun Z => (sourceMomentKernel γ Z.1 v)⁻¹.mulVec (Z.2 v l))
    (continuousAt_sourceCrossRegression γ Q C v l hK)

theorem sourceMomentReaction_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Zn : (n : ℕ) → Ω n → (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ))
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ Zn (Q,C)) (γ : (Fin p → S) → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ProbabilityLimit μ (fun n ω => sourceMomentReaction γ (Zn n ω).1 (Zn n ω).2)
      (sourceMomentReaction γ Q C) :=
  probabilityLimit_continuousAt μ Zn (Q,C) hZ
    (fun Z => sourceMomentReaction γ Z.1 Z.2) (continuousAt_sourceMomentReaction γ Q C hK)

theorem sourceMomentReaction_probability_to_population {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Zn : (n : ℕ) → Ω n → (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ))
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ Zn (Q,C)) (γ : (Fin p → S) → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (lam : S → ℝ) (j : S → Option R → R → ℝ)
    (hStein : ∀ v l r, (sourceMomentKernel γ Q v)⁻¹.mulVec (C v l) r = lam v * j v l r) :
    ProbabilityLimit μ (fun n ω => sourceMomentReaction γ (Zn n ω).1 (Zn n ω).2)
      (sourcePopulationReaction γ lam Q j) := by
  rw [← sourceMomentReaction_eq_population γ Q C lam j hStein]
  exact sourceMomentReaction_probability_limit μ Zn Q C hZ γ hK

end OnsagerContinuity
end AmpLean
