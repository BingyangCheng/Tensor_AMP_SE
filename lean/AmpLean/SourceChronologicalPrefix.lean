import AmpLean.NativeChannelSchedule
import AmpLean.SourceQueryFamilyLift

/-! Literal chronological restrictions of the scalar source history.
An old lifted query is the actual new query at its original clock, applied
to that clock's prefix. This identity is purely deterministic. -/

namespace AmpLean
set_option maxHeartbeats 2200000

def sourceStackPrefixIndex (t u : ℕ) (htu : t ≤ u)
    (r : GaussianStackIndex Unit t) : GaussianStackIndex Unit u :=
  sourceStackAt u ⟨sourceStackClock t r,(sourceStackClock_lt t r).trans_le htu⟩

theorem sourceStackPrefixIndex_clock (t u : ℕ) (htu : t ≤ u)
    (r : GaussianStackIndex Unit t) :
    sourceStackClock u (sourceStackPrefixIndex t u htu r) = sourceStackClock t r :=
  sourceStackAt_clock u _

theorem sourceStackPrefixIndex_refl (t : ℕ) (r : GaussianStackIndex Unit t) :
    sourceStackPrefixIndex t t le_rfl r = r :=
  sourceStackAt_clock_inverse t r

theorem sourceStackPrefixIndex_comp (t u v : ℕ) (htu : t ≤ u) (huv : u ≤ v)
    (r : GaussianStackIndex Unit t) :
    sourceStackPrefixIndex u v huv (sourceStackPrefixIndex t u htu r) =
      sourceStackPrefixIndex t v (htu.trans huv) r := by
  apply sourceStackClock_injective v
  simp only [sourceStackPrefixIndex_clock]

theorem sourceStackPrefixIndex_successor (t u : ℕ) (htu : t ≤ u)
    (r : GaussianStackIndex Unit t) :
    sourceStackPrefixIndex t (u+1) (htu.trans (Nat.le_succ u)) r =
      Sum.inl (sourceStackPrefixIndex t u htu r) := by
  apply sourceStackClock_injective (u+1)
  rw [sourceStackPrefixIndex_clock]
  change sourceStackClock t r = sourceStackClock u (sourceStackPrefixIndex t u htu r)
  exact (sourceStackPrefixIndex_clock t u htu r).symm

noncomputable def sourceChronologicalRestrict (C : Type*) [Fintype C]
    (t u : ℕ) (htu : t ≤ u) :
    EuclideanSpace ℝ (C ⊕ GaussianStackIndex Unit u) →
      EuclideanSpace ℝ (C ⊕ GaussianStackIndex Unit t) :=
  euclideanHistoryRestrict C (GaussianStackIndex Unit t)
    (GaussianStackIndex Unit u) (sourceStackPrefixIndex t u htu)

theorem sourceChronologicalRestrict_refl (C : Type*) [Fintype C]
    (t : ℕ) (x : EuclideanSpace ℝ (C ⊕ GaussianStackIndex Unit t)) :
    sourceChronologicalRestrict C t t le_rfl x = x := by
  ext c
  cases c with
  | inl c => rfl
  | inr r =>
      change x (Sum.inr (sourceStackPrefixIndex t t le_rfl r)) = x (Sum.inr r)
      rw [sourceStackPrefixIndex_refl]

theorem sourceChronologicalRestrict_comp (C : Type*) [Fintype C]
    (t u v : ℕ) (htu : t ≤ u) (huv : u ≤ v)
    (x : EuclideanSpace ℝ (C ⊕ GaussianStackIndex Unit v)) :
    sourceChronologicalRestrict C t u htu (sourceChronologicalRestrict C u v huv x) =
      sourceChronologicalRestrict C t v (htu.trans huv) x := by
  ext c
  cases c with
  | inl c => rfl
  | inr r =>
      change x (Sum.inr (sourceStackPrefixIndex u v huv (sourceStackPrefixIndex t u htu r))) = _
      rw [sourceStackPrefixIndex_comp]
      rfl

theorem sourceChronologicalRestrict_successor (C : Type*) [Fintype C]
    (t u : ℕ) (htu : t ≤ u)
    (x : EuclideanSpace ℝ (C ⊕ GaussianStackIndex Unit (u+1))) :
    sourceChronologicalRestrict C t u htu
        (euclideanHistoryRestrict C (GaussianStackIndex Unit u)
          (GaussianStackIndex Unit (u+1)) Sum.inl x) =
      sourceChronologicalRestrict C t (u+1) (htu.trans (Nat.le_succ u)) x := by
  ext c
  cases c with
  | inl c => rfl
  | inr r =>
      change x (Sum.inr (Sum.inl (sourceStackPrefixIndex t u htu r))) = _
      rw [← sourceStackPrefixIndex_successor]
      rfl

theorem sourceQueryFamilyLift_clock_readout {S : Type} {C : S → Type*}
    [∀ s, Fintype (C s)]
    (q : (t : ℕ) → (s : S) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (u : ℕ) (s : S) (l : Option (GaussianStackIndex Unit u))
    (x : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit u)) :
    sourceQueryFamilyLift q u s l x = q (sourceQueryClock u l) s
      (sourceChronologicalRestrict (C s) (sourceQueryClock u l) u (sourceQueryClock_le u l) x) := by
  induction u with
  | zero =>
      cases l with
      | none => simp only [sourceQueryFamilyLift_new,sourceQueryClock,Option.elim,
          sourceChronologicalRestrict_refl]
      | some r => exact r.elim
  | succ u ih =>
      cases l with
      | none => simp only [sourceQueryFamilyLift_new,sourceQueryClock,Option.elim,
          sourceChronologicalRestrict_refl]
      | some r =>
          obtain ⟨l,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit u)).surjective r
          rw [sourceQueryFamilyLift_prefix,ih,sourceChronologicalRestrict_successor]
          cases l <;> rfl

end AmpLean
