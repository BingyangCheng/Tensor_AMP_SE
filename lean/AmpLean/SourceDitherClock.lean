import AmpLean.SourceDitherPopulation

/-! A single finite dither vector for the entire source horizon. Old queries
keep their original noise coordinate when the chronological stack grows.
The clock is injective through the chosen horizon, so no distinct-query
noise allocation remains an external assumption in the population results. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1700000

def sourceStackClock : (t : ℕ) → GaussianStackIndex Unit t → ℕ
  | 0 => Empty.elim
  | t+1 => Sum.elim (sourceStackClock t) (fun _ => t)

theorem sourceStackClock_lt (t : ℕ) (r : GaussianStackIndex Unit t) :
    sourceStackClock t r < t := by
  induction t with
  | zero => exact r.elim
  | succ t ih =>
    cases r with
    | inl r => exact (ih r).trans (Nat.lt_succ_self t)
    | inr r => exact Nat.lt_succ_self t

theorem sourceStackClock_injective (t : ℕ) : Function.Injective (sourceStackClock t) := by
  induction t with
  | zero => intro r; exact r.elim
  | succ t ih =>
    intro r u h
    cases r with
    | inl r =>
      cases u with
      | inl u => exact congrArg Sum.inl (ih h)
      | inr u =>
        have hb := sourceStackClock_lt t r
        change sourceStackClock t r = t at h
        omega
    | inr r =>
      cases u with
      | inl u =>
        have hb := sourceStackClock_lt t u
        change t = sourceStackClock t u at h
        omega
      | inr u => exact congrArg Sum.inr (Subsingleton.elim r u)

def sourceQueryClock (t : ℕ) : Option (GaussianStackIndex Unit t) → ℕ :=
  fun r => r.elim t (sourceStackClock t)

theorem sourceQueryClock_le (t : ℕ) (r : Option (GaussianStackIndex Unit t)) :
    sourceQueryClock t r ≤ t := by
  cases r with
  | none => exact le_rfl
  | some r => exact (sourceStackClock_lt t r).le

theorem sourceQueryClock_injective (t : ℕ) : Function.Injective (sourceQueryClock t) := by
  intro r u h
  cases r with
  | none =>
    cases u with
    | none => rfl
    | some u =>
      have hb := sourceStackClock_lt t u
      change t = sourceStackClock t u at h
      omega
  | some r =>
    cases u with
    | none =>
      have hb := sourceStackClock_lt t r
      change sourceStackClock t r = t at h
      omega
    | some u => exact congrArg some (sourceStackClock_injective t h)

def sourceDitherTime (T t : ℕ) (r : Option (GaussianStackIndex Unit t)) : Fin (T+1) :=
  ⟨min (sourceQueryClock t r) T, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem sourceDitherTime_injective (T t : ℕ) (ht : t ≤ T) :
    Function.Injective (sourceDitherTime T t) := by
  intro r u h
  apply sourceQueryClock_injective t
  have hv := congrArg Fin.val h
  simpa only [sourceDitherTime, min_eq_left ((sourceQueryClock_le t r).trans ht),
    min_eq_left ((sourceQueryClock_le t u).trans ht)] using hv

theorem sourceDitherTime_prefix (T t : ℕ) (r : Option (GaussianStackIndex Unit t)) :
    sourceDitherTime T (t+1) (some (sourceNewQueryIndex (GaussianStackIndex Unit t) r)) =
      sourceDitherTime T t r := by
  apply Fin.ext
  cases r <;> rfl

theorem sourceDitherRowMaps_prefix {S : Type} {C : S → Type*} [∀ s, Fintype (C s)]
    (T : ℕ) (δ : ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (hprefix : ∀ t s r x,
      φ (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) r)) x =
        φ t s r (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x))
    (t : ℕ) (s : S) (r : Option (GaussianStackIndex Unit t))
    (x : EuclideanSpace ℝ ((C s ⊕ Fin (T+1)) ⊕ GaussianStackIndex Unit (t+1))) :
    sourceDitherRowMap (φ (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) r)))
      (Real.sqrt δ) (sourceDitherTime T (t+1) (some (sourceNewQueryIndex (GaussianStackIndex Unit t) r))) x =
      sourceDitherRowMap (φ t s r) (Real.sqrt δ) (sourceDitherTime T t r)
        (euclideanHistoryRestrict (C s ⊕ Fin (T+1)) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x) := by
  unfold sourceDitherRowMap
  rw [hprefix, sourceDitherTime_prefix]
  rfl

section Source
variable {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ a, (e a)^2) (η s))
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)

include hη

theorem sourceFixedHorizonDitherGram_posDef (T t : ℕ) (ht : t ≤ T)
    (hφ : ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (δ : ℝ) (hδ : 0 < δ) (hlam : ∀ s, 0 < lam s) (s : S) :
    (Matrix.of (fun i j => sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := Fin (T+1)) (η s))
      (sourceDitherPopulationFactor η γ lam φ (sourceDitherTime T) δ t) lam
      (fun s j => sourceDitherRowMap (φ t s j) (Real.sqrt δ) (sourceDitherTime T t j)) i j s)).PosDef :=
  sourceDitherPopulationQueryGram_posDef η γ lam φ (sourceDitherTime T) hη A t
    hφ (sourceDitherTime_injective T t ht) δ hδ hlam s

theorem sourceFilledDitherPopulationLaw_tendsto_zero
    (hγ : ∀ u, 0 ≤ γ u) (ε δ : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hδ0 : ∀ n, 0 ≤ δ n) (τ : ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (T : ℕ) (hφ : ∀ t < T, ∀ s j, LipschitzWith (A t s j) (φ t s j)) (s : S) :
    Tendsto (fun n => wassersteinTwo
      (gaussianHistorySecondMomentLaw (η s)
        (sourceDitherPopulationFactor η (sameDegreeFillAmplitudes γ (ε n) τ) lam φ
          (sourceDitherTime T) (δ n) T s) (hη s))
      (gaussianHistorySecondMomentLaw (η s) (sourcePopulationFactor η γ lam φ T s) (hη s)))
      atTop (𝓝 0) :=
  sourceDitherPopulationLaw_tendsto_zero η γ lam φ (sourceDitherTime T) hη A
    (fun n => sameDegreeFillAmplitudes γ (ε n) τ) (sameDegreeFillAmplitudes_tendsto γ hγ ε hε τ)
    δ hδ0 hlam hδ T hφ (fun t ht => sourceDitherTime_injective T t ht.le) s

end Source
end AmpLean
