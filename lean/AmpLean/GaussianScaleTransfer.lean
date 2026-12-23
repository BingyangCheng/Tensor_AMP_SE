import AmpLean.GaussianModel
import AmpLean.HistoryKernelBounds
import AmpLean.ProbabilityContinuity

/-! Replacing history-dependent species scales by their deterministic limits
using a shared, independent Gaussian vector. No positive lower scale is needed. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem gaussian_diagonal_energy {D : Type*} [Fintype D] [DecidableEq D]
    (a : D → ℝ) :
    ∫ g, (∑ i, (a i * g i)^2) ∂standardGaussianVector D = ∑ i, (a i)^2 := by
  simpa [Matrix.mulVec_diagonal, Matrix.diagonal_apply] using
    standardGaussianVector_matrix_energy (Matrix.diagonal a)

theorem gaussian_diagonal_normalized_tail {D : Type*} [Fintype D] [DecidableEq D]
    (a : D → ℝ) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    (standardGaussianVector D).real {g | ε ≤ (∑ i, (a i * g i)^2) / d} ≤
      (∑ i, (a i)^2) / (d * ε) := by
  have hi : Integrable (fun g => (∑ i, (a i * g i)^2) / d)
      (standardGaussianVector D) := by
    apply Integrable.div_const
    apply integrable_finset_sum
    intro i _
    simpa only [Matrix.mulVec_diagonal] using
      (standardGaussianVector_matrix_memLp (Matrix.diagonal a) i).integrable_sq
  have hn : 0 ≤ᵐ[standardGaussianVector D] (fun g => (∑ i, (a i * g i)^2) / d) :=
    Eventually.of_forall (fun g => div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hd.le)
  have h := mul_meas_ge_le_integral_of_nonneg hn hi ε
  rw [integral_div, gaussian_diagonal_energy] at h
  have hh := (le_div_iff₀ hε).mpr (by simpa [mul_comm] using h)
  simpa [div_div] using hh

theorem gaussian_species_scale_tail {Θ D S : Type*}
    [MeasurableSpace Θ] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype S] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (σ : D → S) (c : Θ → S → ℝ) (hc : Measurable c) (b : S → ℝ)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    (ν.prod (standardGaussianVector D)).real
      {z | ε ≤ (∑ i, ((c z.1 (σ i) - b (σ i)) * z.2 i)^2) / Fintype.card D} ≤
      δ^2 / ε + ν.real {θ | δ ≤ dist (c θ) b} := by
  have hd : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hE : MeasurableSet {θ | dist (c θ) b < δ} :=
    measurableSet_lt (hc.dist measurable_const) measurable_const
  have hfun : Measurable (fun z : Θ × (D → ℝ) =>
      (∑ i, ((c z.1 (σ i) - b (σ i)) * z.2 i)^2) / (Fintype.card D : ℝ)) := by
    fun_prop
  have ht := history_product_event_bound_real ν (standardGaussianVector D)
    {θ | dist (c θ) b < δ} hE
    {z | ε ≤ (∑ i, ((c z.1 (σ i) - b (σ i)) * z.2 i)^2) / Fintype.card D}
    (measurableSet_le measurable_const hfun) (δ^2 / ε) (by positivity) (by
      intro θ hθ
      have hs : (∑ i, (c θ (σ i) - b (σ i))^2) ≤ (Fintype.card D : ℝ) * δ^2 := by
        calc
          _ ≤ ∑ _ : D, δ^2 := by
            apply Finset.sum_le_sum
            intro i _
            have ha : |c θ (σ i) - b (σ i)| ≤ δ := by
              exact (show dist (c θ (σ i)) (b (σ i)) ≤ dist (c θ) b from
                dist_le_pi_dist _ _ (σ i)).trans hθ.le
            nlinarith [sq_abs (c θ (σ i) - b (σ i)), abs_nonneg (c θ (σ i) - b (σ i))]
          _ = _ := by simp
      calc
        _ ≤ (∑ i, (c θ (σ i) - b (σ i))^2) / ((Fintype.card D : ℝ) * ε) :=
          gaussian_diagonal_normalized_tail _ _ ε hd hε
        _ ≤ ((Fintype.card D : ℝ) * δ^2) / ((Fintype.card D : ℝ) * ε) :=
          div_le_div_of_nonneg_right hs (by positivity)
        _ = δ^2 / ε := by field_simp; ring)
  simpa only [Set.compl_setOf, not_lt] using ht

theorem gaussian_species_scale_probability_limit {Θ D : ℕ → Type*} {S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] [Fintype S]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (c : (n : ℕ) → Θ n → S → ℝ)
    (hc : ∀ n, Measurable (c n)) (b : S → ℝ) (hlim : ProbabilityLimit ν c b) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => (∑ i, ((c n z.1 (σ n i) - b (σ n i)) * z.2 i)^2) /
        Fintype.card (D n)) 0 := by
  intro ε hε
  have hn (n : ℕ) (z : Θ n × (D n → ℝ)) :
      0 ≤ (∑ i, ((c n z.1 (σ n i) - b (σ n i)) * z.2 i)^2) /
        (Fintype.card (D n) : ℝ) := by positivity
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (hn _ _)]
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := Real.sqrt (η * ε / 2)
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hsq : δ^2 = η * ε / 2 := Real.sq_sqrt (by positivity)
  have hratio : δ^2 / ε = η / 2 := by rw [hsq]; field_simp; ring
  have hb := (Metric.tendsto_nhds.mp (hlim δ hδ)) (η / 2) (by positivity)
  filter_upwards [hb] with n hn'
  have hsmall : (ν n).real {θ | δ ≤ dist (c n θ) b} < η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hn'
  have ht := gaussian_species_scale_tail (ν n) (σ n) (c n) (hc n) b δ ε hδ hε
  rw [hratio] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end AmpLean
