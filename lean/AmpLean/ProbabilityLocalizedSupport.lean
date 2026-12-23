import AmpLean.ProbabilityClosedSupport

/-! Closed constraints valid with asymptotically full probability pass to a
deterministic probability limit. This permits spectral bounds only on good
history events; no condition is imposed on their complements. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem probabilityLimit_mem_closed_of_bad_probability {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (x : E) (hx : ProbabilityLimit μ X x)
    (C : Set E) (hC : IsClosed C)
    (hbad : Tendsto (fun n => (μ n).real {ω | X n ω ∉ C}) atTop (𝓝 0)) : x ∈ C := by
  by_contra hn
  have hgood := probabilityLimit_bad_neighborhood μ X x hx Cᶜ (hC.isOpen_compl.mem_nhds hn)
  have hsum := hgood.add hbad
  have hbound (n : ℕ) : (1 : ℝ) ≤
      (μ n).real {ω | X n ω ∉ Cᶜ} + (μ n).real {ω | X n ω ∉ C} := by
    have hu : {ω | X n ω ∉ Cᶜ} ∪ {ω | X n ω ∉ C} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff, not_not, Set.mem_univ,
        iff_true]
      exact em _
    have h := measureReal_union_le (μ := μ n) {ω | X n ω ∉ Cᶜ} {ω | X n ω ∉ C}
    simpa only [hu, measureReal_univ_eq_one] using h
  have h10 : (1 : ℝ) ≤ 0+0 := ge_of_tendsto (x := (atTop : Filter ℕ)) hsum (Eventually.of_forall hbound)
  norm_num at h10

theorem probabilityLimit_mem_closed_on_good_events {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → E) (x : E) (hx : ProbabilityLimit μ X x)
    (C : Set E) (hC : IsClosed C) (G : (n : ℕ) → Set (Ω n))
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0))
    (hmem : ∀ n ω, ω ∈ G n → X n ω ∈ C) : x ∈ C := by
  apply probabilityLimit_mem_closed_of_bad_probability μ X x hx C hC
  apply squeeze_zero (fun n => measureReal_nonneg) _ hbad
  intro n
  exact measureReal_mono (μ := μ n) (show {ω | X n ω ∉ C} ⊆ (G n)ᶜ from by
    intro ω hω
    exact fun h => hω (hmem n ω h))

theorem matrix_lower_bound_of_probability_limit {Ω : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Ω n)] [Fintype R] [DecidableEq R]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A : (n : ℕ) → Ω n → Matrix R R ℝ) (A₀ : Matrix R R ℝ)
    (hA : ProbabilityLimit (E := R → R → ℝ) μ A A₀)
    (G : (n : ℕ) → Set (Ω n)) (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0))
    (c : ℝ) (hbound : ∀ n ω, ω ∈ G n → (A n ω-c • (1 : Matrix R R ℝ)).PosSemidef) :
    (A₀-c • (1 : Matrix R R ℝ)).PosSemidef := by
  letI : PseudoMetricSpace (Matrix R R ℝ) :=
    inferInstanceAs (PseudoMetricSpace (R → R → ℝ))
  exact probabilityLimit_mem_closed_on_good_events μ A A₀ hA
    {B : Matrix R R ℝ | (B-c • (1 : Matrix R R ℝ)).PosSemidef}
    (isClosed_real_posSemidef.preimage (by fun_prop)) G hbad hbound

end AmpLean
