import AmpLean.NativeChannelSchedule

/-! The preceding macro block is precisely the image of the full channel
tuple injection. A sum supported on that block counts each tuple once. -/

namespace AmpLean
set_option maxHeartbeats 1800000

section Block
variable {M : Type*} {P : M → Type*} {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (u : ℕ) (hp : 0 < u/L)

theorem nativePriorBlockIndex_range (r : GaussianStackIndex Unit u) :
    r ∈ Set.range (nativePriorBlockIndex ord hL u hp) ↔
      sourceStackClock u r/L = u/L-1 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact nativePriorBlockIndex_macro ord hL u hp q
  · intro hr
    refine ⟨nativeMicroChannel ord hL (sourceStackClock u r),?_⟩
    apply sourceStackClock_injective u
    rw [nativePriorBlockIndex_clock,← hr,nativeMicroTime_decode]

theorem nativePriorBlockIndex_decode (r : GaussianStackIndex Unit u)
    (hr : sourceStackClock u r/L = u/L-1) :
    nativePriorBlockIndex ord hL u hp
      (nativeMicroChannel ord hL (sourceStackClock u r)) = r := by
  apply sourceStackClock_injective u
  rw [nativePriorBlockIndex_clock,← hr,nativeMicroTime_decode]

theorem nativePreviousBlock_sum [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)]
    (F : GaussianStackIndex Unit u → ℝ)
    (hzero : ∀ r, sourceStackClock u r/L ≠ u/L-1 → F r = 0) :
    (∑ r, F r) = ∑ q : (m : M) → P m, F (nativePriorBlockIndex ord hL u hp q) := by
  classical
  symm
  apply Fintype.sum_of_injective (nativePriorBlockIndex ord hL u hp)
    (nativePriorBlockIndex_injective ord hL u hp)
    (fun q => F (nativePriorBlockIndex ord hL u hp q)) F
  · intro r hr
    apply hzero r
    intro he
    exact hr ((nativePriorBlockIndex_range ord hL u hp r).mpr he)
  · intro q
    rfl

end Block
end AmpLean
