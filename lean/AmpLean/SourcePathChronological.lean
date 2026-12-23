import AmpLean.SourceChronologicalPrefix
import AmpLean.SourceProjectedRows

/-! Chronological coordinates of the actual corrected source path. Earlier
full rows are restrictions of the final row on the same tensor sample;
this is a deterministic path identity, independent of population SE. -/

namespace AmpLean
set_option maxHeartbeats 2200000

section Path
variable {Θ D S : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e0 : Θ)

theorem sourcePathRow_chronologicalPrefix (u t : ℕ) (htu : t ≤ u) (s : S) (i : D) :
    sourceChronologicalRestrict (C s) t u htu
      (sourcePathRow e σ φ β γ G e0 u s i) =
      sourcePathRow e σ φ β γ G e0 t s i := by
  induction u generalizing t with
  | zero =>
      have ht : t = 0 := Nat.eq_zero_of_le_zero htu
      subst t
      exact sourceChronologicalRestrict_refl _ _ _
  | succ u ih =>
      by_cases ht : t ≤ u
      · rw [← sourceChronologicalRestrict_successor (C s) t u ht]
        change sourceChronologicalRestrict (C s) t u ht
          (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit u)
            (GaussianStackIndex Unit (u+1)) Sum.inl
            (sourceHistoryRow e s (u+1)
              (sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 (u+1)) i)) = _
        rw [sourceHistoryRow_prefix]
        exact ih t ht
      · have ht : t = u+1 := by omega
        subst t
        exact sourceChronologicalRestrict_refl _ _ _

theorem sourcePathRow_static (u : ℕ) (s : S) (i : D) (c : C s) :
    sourcePathRow e σ φ β γ G e0 u s i (Sum.inl c) = e s e0 i c := by
  change e s (gaussianHistoryInitial u
    (sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 u)) i c = _
  rw [sourceCorrectedPath_initial]

theorem sourcePathRow_response (U u : ℕ) (hu : u < U) (s : S) (i : D) :
    sourcePathRow e σ φ β γ G e0 U s i (Sum.inr (sourceStackAt U ⟨u,hu⟩)) =
      sourceCorrectedResponse (sourceRowQueries e σ φ) σ β γ G u
        (sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 u) i := by
  have h := congrArg (fun x : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit (u+1)) =>
    x (Sum.inr (Sum.inr ())))
      (sourcePathRow_chronologicalPrefix e σ φ β γ G e0 U (u+1) (Nat.succ_le_of_lt hu) s i)
  have hi : sourceStackPrefixIndex (u+1) U (Nat.succ_le_of_lt hu) (Sum.inr ()) =
      sourceStackAt U ⟨u,hu⟩ := by
    apply sourceStackClock_injective U
    rw [sourceStackPrefixIndex_clock,sourceStackAt_clock]
    rfl
  change sourcePathRow e σ φ β γ G e0 U s i
    (Sum.inr (sourceStackPrefixIndex (u+1) U (Nat.succ_le_of_lt hu) (Sum.inr ()))) = _ at h
  rw [hi] at h
  exact h

theorem sourcePathRow_newQuery_prefix (U u : ℕ) (hu : u ≤ U) (i : D) :
    sourceRowQueries e σ φ u
        (sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 u) i =
      φ u (σ i) none (sourceChronologicalRestrict (C (σ i)) u U hu
        (sourcePathRow e σ φ β γ G e0 U (σ i) i)) := by
  rw [sourcePathRow_chronologicalPrefix]
  rfl

end Path
end AmpLean
