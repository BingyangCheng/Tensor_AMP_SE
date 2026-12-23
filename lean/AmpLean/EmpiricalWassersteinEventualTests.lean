import AmpLean.EmpiricalWassersteinLimit

/-! The eventual-nonempty W2 row statistic supplies the actual normalized
PL(2) row tests on the full sequence, including its finite prefix. -/

open MeasureTheory Filter
namespace AmpLean

theorem eventual_empiricalWassersteinTwo_pseudoLipschitzTwoRowLimit
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (H : (n : ℕ) → Ω n → I n → E) (ρ : SecondMomentLaw E)
    (hne : ∀ᶠ n in atTop, Nonempty (I n))
    (hw : ProbabilityLimit μ (fun n ω => empiricalWassersteinTwo (H n ω) ρ) 0) :
    PseudoLipschitzTwoRowLimit μ H ρ.measure := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hne
  letI : ∀ n, Nonempty (I (n+N)) := fun n => hN (n+N) (by omega)
  have hs := (probabilityLimit_shift_iff μ
    (fun n ω => empiricalWassersteinTwo (H n ω) ρ) 0 N).mpr hw
  have hr := empirical_wassersteinTwo_pseudoLipschitzTwoRowLimit
    (fun n => μ (n+N)) (fun n => H (n+N)) ρ
    (by simpa only [empiricalWassersteinTwo_nonempty] using hs)
  exact (pseudoLipschitzTwoRowLimit_shift_iff μ H ρ.measure N).mp hr

end AmpLean
