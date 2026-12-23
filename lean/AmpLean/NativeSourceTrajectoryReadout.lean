import AmpLean.NativeChannelSchedule
import AmpLean.NativeCoreAnswerReadout
import AmpLean.NativePopulationTrajectory

/-! A literal finite-horizon source readout includes all native iterates,
including the final denoised iterate not stored as a primitive query.
The coordinate maps and Lipschitz bound use only native row regularity
strictly within that horizon. -/

namespace AmpLean
open scoped NNReal
set_option maxHeartbeats 2400000

section Horizon
variable {M : Type*} {P : M → Type*} {L : ℕ}

def nativeHorizonBlockIndex (ord : ((m : M) → P m) ≃ Fin L)
    (H : ℕ) (t : Fin H) (r : (m : M) → P m) :
    GaussianStackIndex Unit (H*L) :=
  sourceStackAt _ ⟨nativeMicroTime L ord t.val r,by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr t.isLt)
    dsimp only [nativeMicroTime]
    nlinarith [(ord r).isLt]⟩

theorem nativeHorizonBlockIndex_clock (ord : ((m : M) → P m) ≃ Fin L)
    (H : ℕ) (t : Fin H) (r : (m : M) → P m) :
    sourceStackClock (H*L) (nativeHorizonBlockIndex ord H t r) =
      nativeMicroTime L ord t.val r :=
  sourceStackAt_clock _ _

theorem nativeHorizonBlockIndex_injective (ord : ((m : M) → P m) ≃ Fin L) (H : ℕ) :
    Function.Injective (fun z : Fin H × ((m : M) → P m) =>
      nativeHorizonBlockIndex ord H z.1 z.2) := by
  intro z w h
  have hc := congrArg (sourceStackClock (H*L)) h
  simp only [nativeHorizonBlockIndex_clock] at hc
  rcases Prod.mk.inj (nativeMicroTime_injective ord hc) with ⟨ht,hr⟩
  exact Prod.ext (Fin.ext ht) hr

def nativeHorizonBlockEquiv (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L) (H : ℕ) :
    (Fin H × ((m : M) → P m)) ≃ GaussianStackIndex Unit (H*L) where
  toFun z := nativeHorizonBlockIndex ord H z.1 z.2
  invFun r := (⟨sourceStackClock (H*L) r/L,
    nativeMacro_lt_horizon hL H _ (sourceStackClock_lt _ r)⟩,
    nativeMicroChannel ord hL (sourceStackClock (H*L) r))
  left_inv z := by
    apply Prod.ext
    · apply Fin.ext
      simp only [nativeHorizonBlockIndex_clock,nativeMicroTime_div]
    · apply ord.injective
      apply Fin.ext
      simp only [nativeMicroChannel,Equiv.apply_symm_apply,
        nativeHorizonBlockIndex_clock,nativeMicroTime_mod]
  right_inv r := by
    apply sourceStackClock_injective (H*L)
    simp only [nativeHorizonBlockIndex_clock,nativeMicroTime_decode]

end Horizon

section Readout
variable {M : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (C : ((m : M) → P m) → ℝ) (n : M) (H : ℕ)

noncomputable def nativeSourceResidualReadout :
    EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L)) →L[ℝ]
      EuclideanSpace ℝ (NativePopulationIndex (P n) H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => euclideanStaticCoordinates (NativePopulationIndex (P n) H)
        (Sum.elim (fun c => x (Sum.inl c))
          (fun sp => nativeCoreAnswerReadout C n (nativeHorizonBlockIndex ord H sp.1)
            (fun r => x (Sum.inr r)) sp.2))
      map_add' := by
        intro x y
        ext c
        cases c with
        | inl c => rfl
        | inr sp =>
          change nativeCoreAnswerReadout C n (nativeHorizonBlockIndex ord H sp.1)
              ((fun r => x (Sum.inr r))+(fun r => y (Sum.inr r))) sp.2 = _
          rw [map_add]
          rfl
      map_smul' := by
        intro a x
        ext c
        cases c with
        | inl c => rfl
        | inr sp =>
          change nativeCoreAnswerReadout C n (nativeHorizonBlockIndex ord H sp.1)
              (a • (fun r => x (Sum.inr r))) sp.2 = _
          rw [map_smul]
          rfl }

theorem nativeSourceResidualReadout_static
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L)))
    (c : P n ⊕ P n) :
    nativeSourceResidualReadout ord C n H x (Sum.inl c) = x (Sum.inl c) := rfl

theorem nativeSourceResidualReadout_field
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L)))
    (s : Fin H) (a : P n) :
    nativeSourceResidualReadout ord C n H x (Sum.inr (s,a)) =
      ∑ r : (m : {m : M // m ≠ n}) → P m,
        C ((Equiv.piSplitAt n P).symm (a,r)) *
          x (Sum.inr (nativeHorizonBlockIndex ord H s ((Equiv.piSplitAt n P).symm (a,r)))) :=
  nativeCoreAnswerReadout_complement C n _ _ a

noncomputable def nativeSourceTrajectoryReadout
    (Θ : ℕ → EuclideanSpace ℝ (P n × P n)) (K : ℕ → NativeCovariance (P n))
    (f : ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L))) :
    EuclideanSpace ℝ (NativeTrajectoryIndex (P n) H) :=
  nativePopulationTrajectory f Θ K H (nativeSourceResidualReadout ord C n H x)

theorem nativeSourceTrajectoryReadout_lipschitz
    (Θ : ℕ → EuclideanSpace ℝ (P n × P n)) (K : ℕ → NativeCovariance (P n))
    (f : ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : ∀ t < H, NativeRowMapRegular (f t)) :
    ∃ A, LipschitzWith A (nativeSourceTrajectoryReadout ord C n H Θ K f) := by
  obtain ⟨A,hA⟩ := nativePopulationTrajectory_lipschitz f Θ K H hf
  exact ⟨A*‖nativeSourceResidualReadout ord C n H‖₊,
    hA.comp (nativeSourceResidualReadout ord C n H).lipschitz⟩

theorem nativeSourceTrajectoryReadout_final
    (Θ : ℕ → EuclideanSpace ℝ (P n × P n)) (K : ℕ → NativeCovariance (P n))
    (f : ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hH : 0 < H)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L))) (a : P n) :
    nativeSourceTrajectoryReadout ord C n H Θ K f x (Sum.inr (Sum.inl (Fin.last H,a))) =
      f (H-1) (nativePopulationField Θ H ⟨H-1,by omega⟩
        (nativeSourceResidualReadout ord C n H x)) (K (H-1)) a := by
  rw [nativeSourceTrajectoryReadout,nativePopulationTrajectory_iterate]
  simp only [nativePopulationIterate,Fin.val_last,dif_neg (Nat.ne_of_gt hH)]

end Readout
end AmpLean
