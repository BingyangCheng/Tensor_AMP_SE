import AmpLean.SourceGaussianMomentContinuity
import AmpLean.SourcePopulationConstruction

/-! Amplitude continuity of the actual source population recursion. Gaussian
factors are the recursively constructed principal roots, not an externally
convergent family. The induction permits zero amplitudes and singular query
and field covariance histories. Query maps and the static law remain fixed. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2200000

section Population
variable {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (γseq : ℕ → (Fin p → S) → ℝ) (γ : (Fin p → S) → ℝ)
    (hγ : Tendsto γseq atTop (𝓝 γ)) (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)

include hη hγ hlam

theorem sourcePopulationFactor_tendsto_amplitudes (T : ℕ)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l)) (s : S) :
    Tendsto (fun n => sourcePopulationFactor η (γseq n) lam φ T s)
      atTop (𝓝 (sourcePopulationFactor η γ lam φ T s)) := by
  have hist : ∀ u, u ≤ T → ∀ s,
      Tendsto (fun n => sourcePopulationFactor η (γseq n) lam φ u s)
        atTop (𝓝 (sourcePopulationFactor η γ lam φ u s)) := by
    intro u
    induction u with
    | zero =>
      intro _ s
      exact tendsto_const_nhds
    | succ u ih =>
      intro hu s
      have huT : u < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hu
      have hold := ih (Nat.le_of_succ_le hu)
      have hQ := sourceGaussianQueryOverlap_tendsto η hη
        (fun n => sourcePopulationFactor η (γseq n) lam φ u)
        (sourcePopulationFactor η γ lam φ u) hold lam (φ u) (A u) (hφ u huT)
      have hK := (continuous_sourceFullMomentKernel_joint
        (R := GaussianStackIndex Unit u) (p := p) s).tendsto _ |>.comp
          (hγ.prodMk_nhds hQ)
      have hPSD (n : ℕ) := sourceGaussianFullMomentKernel_posSemidef η
        (sourcePopulationFactor η (γseq n) lam φ u) hη (γseq n) lam hlam
        (φ u) (A u) (hφ u huT) s
      have hroot := totalPSDSqrt_tendsto _ _ hPSD hK
      let e := sourceNewQueryIndex (GaussianStackIndex Unit u)
      have hc : Continuous (fun M : Matrix (Option (GaussianStackIndex Unit u))
          (Option (GaussianStackIndex Unit u)) ℝ => M.submatrix e.symm e.symm) := by
        change Continuous (fun M : Matrix (Option (GaussianStackIndex Unit u))
          (Option (GaussianStackIndex Unit u)) ℝ => fun i j => M (e.symm i) (e.symm j))
        fun_prop
      have hmap := hc.tendsto (totalPSDSqrt (sourceFullMomentKernel γ
        (sourceGaussianQueryOverlap η (sourcePopulationFactor η γ lam φ u) lam (φ u)) s))
      have hout := hmap.comp hroot
      exact hout
  exact hist T le_rfl s

theorem sourcePopulationLaw_tendsto_amplitudes (T : ℕ)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l)) (s : S) :
    Tendsto (fun n => wassersteinTwo
      (gaussianHistorySecondMomentLaw (η s) (sourcePopulationFactor η (γseq n) lam φ T s) (hη s))
      (gaussianHistorySecondMomentLaw (η s) (sourcePopulationFactor η γ lam φ T s) (hη s)))
      atTop (𝓝 0) :=
  gaussianHistory_wassersteinTwo_tendsto (η s) (hη s) _ _
    (sourcePopulationFactor_tendsto_amplitudes η hη γseq γ hγ lam hlam φ A T hφ s)

theorem sourcePopulationReaction_tendsto_amplitudes (T : ℕ)
    (hφ : ∀ t ≤ T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (dφ : (s : S) → Option (GaussianStackIndex Unit T) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T) →
      (GaussianStackIndex Unit T → ℝ) →L[ℝ] ℝ)
    (B : S → Option (GaussianStackIndex Unit T) → GaussianStackIndex Unit T → ℝ≥0)
    (hd : ∀ s l r, LipschitzWith (B s l r) (fun x => dφ s l x (Pi.single r 1))) :
    Tendsto (fun n => sourceGaussianPopulationReaction η
      (sourcePopulationFactor η (γseq n) lam φ T) (γseq n) lam (φ T) dφ)
      atTop (𝓝 (sourceGaussianPopulationReaction η
        (sourcePopulationFactor η γ lam φ T) γ lam (φ T) dφ)) :=
  sourceGaussianPopulationReaction_tendsto η hη _ _
    (fun s => sourcePopulationFactor_tendsto_amplitudes η hη γseq γ hγ lam hlam φ A T
      (fun t ht => hφ t ht.le) s)
    γseq γ hγ lam (φ T) dφ (A T) B (hφ T le_rfl) hd

end Population
end AmpLean
