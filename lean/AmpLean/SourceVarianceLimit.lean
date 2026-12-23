import AmpLean.SourceMomentProbability

/-! The limiting species Schur variance is nonnegative. This follows from
realizable query overlaps and continuity near the invertible limiting kernel. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000

theorem sourceMomentVariance_nonneg_of_probability_limit {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ}
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (q : (n : ℕ) → Θ n → Option R → D n → ℝ)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n) (q n θ)) Q)
    (hK : ∀ v, IsUnit (sourceMomentKernel γ Q v)) :
    0 ≤ sourceMomentVariance γ Q s := by
  by_contra hv
  have hvlt : sourceMomentVariance γ Q s < 0 := lt_of_not_ge hv
  let U := {V : Option R → Option R → S → ℝ |
    (∀ v, IsUnit (sourceMomentKernel γ V v)) ∧ sourceMomentVariance γ V s < 0}
  have hU : U ∈ 𝓝 Q :=
    Filter.inter_mem (sourceMoment_units_nhds γ Q hK)
      ((continuousAt_sourceMomentVariance γ Q s (hK s)).eventually_lt continuousAt_const hvlt)
  have hempty (n : ℕ) (θ : Θ n) : speciesQueryOverlap (σ n) (q n θ) ∉ U := by
    intro hu
    let i : {i : D n // σ n i = s} := Classical.choice inferInstance
    have hn := sourceInnovationVariance_nonneg (σ n) (q n θ) γ i.val
      (by simpa only [sourceHistoryKernel_eq_moments, i.property] using hu.1 s)
    have hn' : 0 ≤ sourceMomentVariance γ (speciesQueryOverlap (σ n) (q n θ)) s := by
      simpa only [sourceInnovationVariance_eq_moments, i.property] using hn
    exact (not_lt_of_ge hn') hu.2
  have h := probabilityLimit_bad_neighborhood ν _ Q hQ U hU
  have he (n : ℕ) : {θ | speciesQueryOverlap (σ n) (q n θ) ∉ U} = Set.univ :=
    Set.eq_univ_iff_forall.mpr (hempty n)
  simp only [he, measureReal_univ_eq_one] at h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h10

end AmpLean
