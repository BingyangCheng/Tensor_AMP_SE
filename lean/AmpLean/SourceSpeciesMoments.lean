import AmpLean.RegressionRowMoments
import AmpLean.SubarrayGaussianMoments
import AmpLean.SourceSpeciesRows

/-! Within-species moments of a source field close to its population regression
sampler. Old field moments remain induction inputs; mean moments are derived. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 800000

theorem source_species_coupled_second_moment {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (W : (n : ℕ) → Θ n → D n → R → ℝ)
    (hW : ∀ n (i : {i : D n // σ n i = s}) r, Measurable (fun θ => W n θ i r))
    (C : R → R → ℝ)
    (hC : ProbabilityLimit ν (fun n θ r q => finiteRowAverage
      (fun i : {i : D n // σ n i = s} => W n θ i r * W n θ i q)) C)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hv : 0 ≤ sourceMomentVariance γ Q s) (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i - normalizedAffineSample
        (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
        (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        (Real.sqrt (Fintype.card (D n)) * X n z i)^2))
      ((∑ r, ∑ q, (sourceMomentRegression γ Q s r * sourceMomentRegression γ Q s q) * C r q)
        + sourceMomentVariance γ Q s) := by
  have hm := linear_row_second_moment_probability_limit ν
    (fun n θ (i : {i : D n // σ n i = s}) r => W n θ i r)
    (sourceMomentRegression γ Q s) C hC
  have h := coupled_subarray_second_moment ν (fun _ i => i.val)
    (fun _ => Subtype.coe_injective)
    (fun n θ (i : {i : D n // σ n i = s}) => ∑ r, sourceMomentRegression γ Q s r * W n θ i r)
    (fun n i => Finset.measurable_sum _ (fun r _ => (hW n i r).const_mul _)) _
    (Real.sqrt (sourceMomentVariance γ Q s)) lam hlam hm
    (by simpa only [sourceSpeciesProportion_eq_card] using hprop) hdim X _
    (fun n z i => sourcePopulationSample_species_row (σ n) (sourceMomentRegression γ Q)
      (W n z.1) γ Q z.2 s i) herr
  simpa only [Real.sq_sqrt hv] using h

theorem source_species_coupled_cross_moment {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (W : (n : ℕ) → Θ n → D n → R → ℝ)
    (hW : ∀ n (i : {i : D n // σ n i = s}) r, Measurable (fun θ => W n θ i r))
    (C : R → R → ℝ)
    (hC : ProbabilityLimit ν (fun n θ r q => finiteRowAverage
      (fun i : {i : D n // σ n i = s} => W n θ i r * W n θ i q)) C)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (r₀ : R) (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i - normalizedAffineSample
        (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
        (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        W n z.1 i r₀ * (Real.sqrt (Fintype.card (D n)) * X n z i)))
      (∑ r, sourceMomentRegression γ Q s r * C r₀ r) := by
  have he := probabilityLimit_continuousAt ν _ C hC
    (fun Z : R → R → ℝ => Z r₀ r₀)
    ((continuous_apply r₀).comp (continuous_apply r₀)).continuousAt
  have hr := probabilityLimit_continuousAt ν _ C hC
    (fun Z : R → R → ℝ => Z r₀) (continuous_apply r₀).continuousAt
  have hm := linear_row_cross_moment_probability_limit ν
    (fun n θ (i : {i : D n // σ n i = s}) => W n θ i r₀)
    (fun n θ (i : {i : D n // σ n i = s}) r => W n θ i r)
    (sourceMomentRegression γ Q s) (C r₀) hr
  exact coupled_subarray_cross_moment ν (fun _ i => i.val) (fun _ => Subtype.coe_injective)
    (fun n θ (i : {i : D n // σ n i = s}) => W n θ i r₀)
    (fun n θ (i : {i : D n // σ n i = s}) => ∑ r, sourceMomentRegression γ Q s r * W n θ i r)
    (fun n i => hW n i r₀)
    (fun n i => Finset.measurable_sum _ (fun r _ => (hW n i r).const_mul _)) _ _
    (Real.sqrt (sourceMomentVariance γ Q s)) lam hlam
    (by simpa only [pow_two] using he) hm
    (by simpa only [sourceSpeciesProportion_eq_card] using hprop) hdim X _
    (fun n z i => sourcePopulationSample_species_row (σ n) (sourceMomentRegression γ Q)
      (W n z.1) γ Q z.2 s i) herr

end AmpLean
