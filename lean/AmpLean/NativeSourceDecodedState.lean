import AmpLean.NativeSourcePathReadout
import AmpLean.NativeJacobianRowLimit

/-! The actual decoded source rows form a finite native state path.
The generic recursion lemma is used below with an internally proved
field identity; it does not supply a path-matching assumption to SE. -/

namespace AmpLean
set_option maxHeartbeats 3200000

theorem nativeAMPState_eq_of_components {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)] (x y : NativeAMPState I P)
    (hp : x.previous = y.previous) (hx : x.current = y.current)
    (hf : x.previousField = y.previousField)
    (hk : x.previousCovariance = y.previousCovariance) : x = y := by
  cases x
  cases y
  cases hp
  cases hx
  cases hf
  cases hk
  rfl

section State
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ)
    (Θ : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : Fin p) → NativeCovariance (P n))
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H : ℕ)
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (γ G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (A X₀ : NativeArrays I P)

noncomputable def nativeSourceDecodedState (t : Fin (H+1)) : NativeAMPState I P where
  current := nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ t
  previous := if ht : t.val = 0 then 0 else
    nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ ⟨t.val-1,by omega⟩
  previousField := if ht : t.val = 0 then 0 else
    nativeSourceDecodedField ord hL C Θ K f H β γ G A X₀ ⟨t.val-1,by omega⟩
  previousCovariance := nativeOracleSavedCovariance K t.val

theorem nativeSourceDecodedState_initial :
    nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ ⟨0,by omega⟩ =
      nativeAMPInitial X₀ := by
  apply nativeAMPState_eq_of_components
  · simp [nativeSourceDecodedState,nativeAMPInitial]
  · exact nativeSourceDecodedIterate_initial ord hL C Θ K f H β γ G A X₀
  · simp [nativeSourceDecodedState,nativeAMPInitial]
  · rfl

theorem nativeSourceDecodedState_successor
    (Ω : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (F : NativeArrays I P → NativeArrays I P) (t : Fin H)
    (hfield : nativeSourceDecodedField ord hL C Θ K f H β γ G A X₀ t =
      fun n => nativeOracleField Θ Ω A F t.val
        (nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ t.castSucc) n) :
    nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ ⟨t.val+1,by omega⟩ =
      nativeOracleStep f Θ Ω K A F t.val
        (nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ t.castSucc) := by
  have ht : t.val+1 ≠ 0 := by omega
  apply nativeAMPState_eq_of_components
  · change (if h : t.val+1 = 0 then 0 else _) = _
    simp only [dif_neg ht,Nat.add_sub_cancel]
    rfl
  · change nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ ⟨t.val+1,by omega⟩ = _
    rw [nativeSourceDecodedIterate_successor,hfield]
    rfl
  · change (if h : t.val+1 = 0 then 0 else _) = _
    simp only [dif_neg ht,Nat.add_sub_cancel]
    exact hfield
  · rfl

theorem nativeSourceDecodedState_path_of_fields
    (Ω : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (F : NativeArrays I P → NativeArrays I P)
    (hfield : ∀ t : Fin H,
      nativeSourceDecodedField ord hL C Θ K f H β γ G A X₀ t =
        fun n => nativeOracleField Θ Ω A F t.val
          (nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ t.castSucc) n)
    (t : Fin (H+1)) :
    nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ t =
      nativeOraclePath f Θ Ω K A X₀ F t.val := by
  have hall : ∀ u (hu : u ≤ H),
      nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ ⟨u,by omega⟩ =
        nativeOraclePath f Θ Ω K A X₀ F u := by
    intro u
    induction u with
    | zero =>
      intro hu
      exact nativeSourceDecodedState_initial ord hL C Θ K f H β γ G A X₀
    | succ u ih =>
      intro hu
      let s : Fin H := ⟨u,by omega⟩
      have hs := nativeSourceDecodedState_successor ord hL C Θ K f H β γ G A X₀ Ω F s (hfield s)
      have hi := ih (by omega : u ≤ H)
      change nativeSourceDecodedState ord hL C Θ K f H β γ G A X₀ s.castSucc =
        nativeOraclePath f Θ Ω K A X₀ F u at hi
      rw [hi] at hs
      exact hs
  exact hall t.val (by omega)

end State
end AmpLean
