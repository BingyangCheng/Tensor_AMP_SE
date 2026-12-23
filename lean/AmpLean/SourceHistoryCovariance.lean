import AmpLean.ProbabilityClosedSupport
import AmpLean.SourceMomentContinuity
import AmpLean.SourceInnovationPSD

/-! The complete population history covariance, including the new coordinate,
is PSD for limits of realizable query overlaps. Regression covariance identities
use the field covariance, not the query Gram. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

noncomputable def sourceFullMomentKernel {R S : Type*} [Fintype S] [DecidableEq S] {p : ℕ}
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S) :
    Matrix (Option R) (Option R) ℝ :=
  fun r t => speciesCovarianceGradient γ (Q r t) s

theorem sourceFullMomentKernel_posSemidef_of_probability_limit
    {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ}
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (q : (n : ℕ) → Θ n → Option R → D n → ℝ)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n) (q n θ)) Q) :
    (sourceFullMomentKernel γ Q s).PosSemidef := by
  letI : PseudoMetricSpace (Matrix (Option R) (Option R) ℝ) :=
    inferInstanceAs (PseudoMetricSpace (Option R → Option R → ℝ))
  have hc : Continuous (fun V : Option R → Option R → S → ℝ => sourceFullMomentKernel γ V s) := by
    unfold sourceFullMomentKernel speciesCovarianceGradient
    fun_prop
  have hl := probabilityLimit_continuousAt ν _ Q hQ
    (fun V => sourceFullMomentKernel γ V s) hc.continuousAt
  apply probabilityLimit_mem_closed ν _ _ hl _ isClosed_real_posSemidef
  intro n θ
  let i : {i : D n // σ n i = s} := Classical.choice inferInstance
  simpa only [sourceFullMomentKernel, i.property] using
    sourceSpeciesKernel_posSemidef (σ n) (q n θ) γ i.val

theorem sourceMomentRegression_normal_equation {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ}
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    (sourceMomentKernel γ Q s).mulVec (sourceMomentRegression γ Q s) =
      sourceMomentCross γ Q s := by
  unfold sourceMomentRegression
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hK), Matrix.one_mulVec]

theorem sourceMomentRegression_cross_identity {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ}
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S)
    (hK : IsUnit (sourceMomentKernel γ Q s)) (r : R) :
    (∑ t, sourceMomentRegression γ Q s t * sourceMomentKernel γ Q s r t) =
      speciesCovarianceGradient γ (Q (some r) none) s := by
  have h := congrFun (sourceMomentRegression_normal_equation γ Q s hK) r
  simpa only [Matrix.mulVec, dotProduct, sourceMomentCross, mul_comm] using h

theorem sourceMomentRegression_second_identity {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ}
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    (∑ r, ∑ t, (sourceMomentRegression γ Q s r * sourceMomentRegression γ Q s t) *
      sourceMomentKernel γ Q s r t) + sourceMomentVariance γ Q s =
      speciesCovarianceGradient γ (Q none none) s := by
  have he : (∑ r, ∑ t, (sourceMomentRegression γ Q s r * sourceMomentRegression γ Q s t) *
      sourceMomentKernel γ Q s r t) =
      dotProduct (sourceMomentCross γ Q s) (sourceMomentRegression γ Q s) := by
    have hn := sourceMomentRegression_normal_equation γ Q s hK
    rw [← hn]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [he, sourceMomentVariance]
  ring

end AmpLean
