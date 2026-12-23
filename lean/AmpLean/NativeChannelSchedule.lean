import AmpLean.NativeSignedCoreField
import AmpLean.SourceDitherClock

/-! A deterministic channel-tuple schedule, with literal chronological
coordinates in the existing source history. Macro blocks are contiguous;
every preceding-block answer is available before every current query. -/

namespace AmpLean
set_option maxHeartbeats 1800000

def sourceStackAt : (t : ℕ) → Fin t → GaussianStackIndex Unit t
  | 0 => fun r => Fin.elim0 r
  | t+1 => fun r => if h : r.val < t then Sum.inl (sourceStackAt t ⟨r.val,h⟩)
      else Sum.inr ()

theorem sourceStackAt_clock (t : ℕ) (r : Fin t) :
    sourceStackClock t (sourceStackAt t r) = r.val := by
  induction t with
  | zero => exact Fin.elim0 r
  | succ t ih =>
    by_cases h : r.val < t
    · simp only [sourceStackAt,dif_pos h,sourceStackClock]
      exact ih ⟨r.val,h⟩
    · have hr : r.val = t := by omega
      simp only [sourceStackAt,dif_neg h,sourceStackClock]
      exact hr.symm

theorem sourceStackAt_clock_inverse (t : ℕ) (r : GaussianStackIndex Unit t) :
    sourceStackAt t ⟨sourceStackClock t r,sourceStackClock_lt t r⟩ = r := by
  apply sourceStackClock_injective t
  exact sourceStackAt_clock t _

def sourceStackFinEquiv (t : ℕ) : GaussianStackIndex Unit t ≃ Fin t where
  toFun r := ⟨sourceStackClock t r,sourceStackClock_lt t r⟩
  invFun := sourceStackAt t
  left_inv := sourceStackAt_clock_inverse t
  right_inv r := Fin.ext (sourceStackAt_clock t r)

theorem sourceStackAt_prefix (t : ℕ) (r : Fin t) :
    sourceStackAt (t+1) ⟨r.val,by omega⟩ = Sum.inl (sourceStackAt t r) := by
  simp only [sourceStackAt,dif_pos r.isLt]

theorem sourceStackAt_last (t : ℕ) :
    sourceStackAt (t+1) (Fin.last t) = Sum.inr () := by
  simp [sourceStackAt,Fin.val_last]

section Schedule
variable {M : Type*} {P : M → Type*}

noncomputable def nativeChannelOrder [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] :
    ((m : M) → P m) ≃ Fin (Fintype.card ((m : M) → P m)) :=
  Fintype.equivFin _

theorem nativeChannelTuple_card [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] :
    Fintype.card ((m : M) → P m) = ∏ m, Fintype.card (P m) :=
  Fintype.card_pi

def nativeMicroTime (L : ℕ) (ord : ((m : M) → P m) ≃ Fin L)
    (t : ℕ) (r : (m : M) → P m) : ℕ :=
  t*L+(ord r).val

theorem nativeMicroTime_div {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (t : ℕ) (r : (m : M) → P m) :
    nativeMicroTime L ord t r / L = t := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt (ord r).isLt
  exact Nat.div_eq_of_lt_le (by dsimp [nativeMicroTime]; omega)
    (by dsimp [nativeMicroTime]; nlinarith [(ord r).isLt])

theorem nativeMicroTime_mod {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (t : ℕ) (r : (m : M) → P m) :
    nativeMicroTime L ord t r % L = (ord r).val := by
  exact Nat.mul_add_mod_of_lt (ord r).isLt

theorem nativeMicroTime_injective {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) :
    Function.Injective (fun z : ℕ × ((m : M) → P m) => nativeMicroTime L ord z.1 z.2) := by
  intro x y h
  have ht : x.1 = y.1 := by
    simpa only [nativeMicroTime_div] using congrArg (fun u => u/L) h
  have hr : x.2 = y.2 := ord.injective (Fin.ext
    (by simpa only [nativeMicroTime_mod] using congrArg (fun u => u%L) h))
  exact Prod.ext ht hr

theorem nativeMicroTime_block_lt {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (s t : ℕ) (hst : s < t) (r q : (m : M) → P m) :
    nativeMicroTime L ord s r < nativeMicroTime L ord t q := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt (ord r).isLt
  have hs : s+1 ≤ t := hst
  dsimp [nativeMicroTime]
  nlinarith [(ord r).isLt,Nat.mul_le_mul_right L hs]

def nativePreviousAnswerIndex {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (t : ℕ) (r q : (m : M) → P m) :
    GaussianStackIndex Unit (nativeMicroTime L ord (t+1) r) :=
  sourceStackAt _ ⟨nativeMicroTime L ord t q,
    nativeMicroTime_block_lt ord t (t+1) (Nat.lt_succ_self t) q r⟩

theorem nativePreviousAnswerIndex_clock {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (t : ℕ) (r q : (m : M) → P m) :
    sourceStackClock _ (nativePreviousAnswerIndex ord t r q) =
      nativeMicroTime L ord t q :=
  sourceStackAt_clock _ _

theorem nativePreviousAnswerIndex_injective {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (t : ℕ) (r : (m : M) → P m) :
    Function.Injective (nativePreviousAnswerIndex ord t r) := by
  intro q q' h
  have hc := congrArg (sourceStackClock _) h
  simp only [nativePreviousAnswerIndex_clock] at hc
  exact (Prod.mk.inj (nativeMicroTime_injective ord hc)).2

def nativeMicroChannel {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (hL : 0 < L) (u : ℕ) : (m : M) → P m :=
  ord.symm ⟨u%L,Nat.mod_lt u hL⟩

theorem nativeMicroTime_decode {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (hL : 0 < L) (u : ℕ) :
    nativeMicroTime L ord (u/L) (nativeMicroChannel ord hL u) = u := by
  simp only [nativeMicroTime,nativeMicroChannel,Equiv.apply_symm_apply]
  exact Nat.div_add_mod' u L

theorem nativePriorBlockTime_lt {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (hL : 0 < L) (u : ℕ) (hu : 0 < u/L) (q : (m : M) → P m) :
    nativeMicroTime L ord (u/L-1) q < u := by
  have ht := nativeMicroTime_block_lt ord (u/L-1) (u/L) (by omega) q
    (nativeMicroChannel ord hL u)
  simpa only [nativeMicroTime_decode] using ht

def nativePriorBlockIndex {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (hL : 0 < L) (u : ℕ) (hu : 0 < u/L) (q : (m : M) → P m) :
    GaussianStackIndex Unit u :=
  sourceStackAt u ⟨nativeMicroTime L ord (u/L-1) q,nativePriorBlockTime_lt ord hL u hu q⟩

theorem nativePriorBlockIndex_clock {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (u : ℕ) (hu : 0 < u/L) (q : (m : M) → P m) :
    sourceStackClock u (nativePriorBlockIndex ord hL u hu q) =
      nativeMicroTime L ord (u/L-1) q :=
  sourceStackAt_clock _ _

theorem nativePriorBlockIndex_injective {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (u : ℕ) (hu : 0 < u/L) :
    Function.Injective (nativePriorBlockIndex ord hL u hu) := by
  intro q q' h
  have hc := congrArg (sourceStackClock u) h
  simp only [nativePriorBlockIndex_clock] at hc
  exact (Prod.mk.inj (nativeMicroTime_injective ord hc)).2

theorem nativePriorBlockIndex_macro {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (u : ℕ) (hu : 0 < u/L) (q : (m : M) → P m) :
    sourceStackClock u (nativePriorBlockIndex ord hL u hu q)/L = u/L-1 := by
  rw [nativePriorBlockIndex_clock,nativeMicroTime_div]

theorem nativeMacro_lt_horizon {L : ℕ} (hL : 0 < L)
    (H u : ℕ) (hu : u < H*L) : u/L < H := by
  exact (Nat.div_lt_iff_lt_mul hL).mpr hu

end Schedule
end AmpLean
