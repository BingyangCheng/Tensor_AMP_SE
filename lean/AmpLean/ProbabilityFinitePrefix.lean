import AmpLean.EmpiricalWassersteinContinuity
import AmpLean.SourceSpeciesRows

/-! Finite prefixes are irrelevant to the probabilistic limits. A positive
limiting species proportion guarantees eventual nonemptiness, so auxiliary
interfaces requiring a nonempty finite row type can be applied after a shift. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean

theorem probabilityLimit_shift_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (x : E) (N : ℕ) :
    ProbabilityLimit (fun n => μ (n+N)) (fun n => X (n+N)) x ↔ ProbabilityLimit μ X x := by
  constructor
  · intro h ε hε
    exact (tendsto_add_atTop_iff_nat N).mp (h ε hε)
  · intro h ε hε
    exact (tendsto_add_atTop_iff_nat N).mpr (h ε hε)

theorem pseudoLipschitzTwoRowLimit_shift_iff
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (H : (n : ℕ) → Ω n → D n → E)
    (ρ : Measure E) (N : ℕ) :
    PseudoLipschitzTwoRowLimit (fun n => μ (n+N)) (fun n => H (n+N)) ρ ↔
      PseudoLipschitzTwoRowLimit μ H ρ := by
  constructor
  · intro h f L hf
    exact (probabilityLimit_shift_iff μ
      (fun n ω => finiteRowAverage (fun i => f (H n ω i))) _ N).mp (h f L hf)
  · intro h f L hf
    exact (probabilityLimit_shift_iff μ
      (fun n ω => finiteRowAverage (fun i => f (H n ω i))) _ N).mpr (h f L hf)

noncomputable def empiricalWassersteinTwo {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (H : I → E) (ν : SecondMomentLaw E) : ℝ := by
  classical
  exact if h : Nonempty I then
    @wassersteinTwo E _ _ (@empiricalSecondMomentLaw I E _ h _ _ _ H) ν else 0

theorem empiricalWassersteinTwo_nonempty {I E : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (H : I → E) (ν : SecondMomentLaw E) :
    empiricalWassersteinTwo H ν = wassersteinTwo (empiricalSecondMomentLaw H) ν := by
  simp only [empiricalWassersteinTwo, dif_pos (inferInstance : Nonempty I)]

theorem measurable_empiricalWassersteinTwo_rows {Ω I E : Type*}
    [MeasurableSpace Ω] [Fintype I] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (H : Ω → I → E) (hH : ∀ i, Measurable (fun ω => H ω i)) (ν : SecondMomentLaw E) :
    Measurable (fun ω => empiricalWassersteinTwo (H ω) ν) := by
  classical
  by_cases h : Nonempty I
  · letI := h
    simpa only [empiricalWassersteinTwo_nonempty] using
      measurable_empirical_wassersteinTwo_rows H hH ν
  · simpa only [empiricalWassersteinTwo, dif_neg h] using
      (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))

theorem sourceSpecies_eventually_nonempty {D : ℕ → Type*} {S : Type*}
    [∀ n, Fintype (D n)] [Fintype S] [DecidableEq S]
    (σ : (n : ℕ) → D n → S) (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ∃ N, ∀ n ≥ N, ∀ s, Nonempty {i : D n // σ n i = s} := by
  have he (s : S) : ∀ᶠ n in atTop, Nonempty {i : D n // σ n i = s} := by
    filter_upwards [(hprop s).eventually (lt_mem_nhds (hlam s))] with n hn
    by_contra h
    have hz : Fintype.card {i : D n // σ n i = s} = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
    rw [sourceSpeciesProportion_eq_card, hz, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hall : ∀ᶠ n in atTop, ∀ s, Nonempty {i : D n // σ n i = s} :=
    (Filter.eventually_all).mpr he
  exact Filter.eventually_atTop.mp hall

end AmpLean
