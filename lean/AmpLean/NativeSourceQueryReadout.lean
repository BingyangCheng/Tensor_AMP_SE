import AmpLean.SourceChronologicalPrefix
import AmpLean.NativeSourceTrajectoryReadout
import AmpLean.NativeSourceQueryRegularity

/-! Every actual lifted scalar query is the corresponding coordinate of
the native iterate readout of the complete primitive history. Only the
preceding macro block is read, even when the query is viewed at a later
source clock. No population overlap match is assumed. -/

namespace AmpLean
set_option maxHeartbeats 2600000

section Readout
variable {M : Type} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : M) → P m) → ℝ)
    (Θ : ℕ → (n : M) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : M) → NativeCovariance (P n))
    (f : (n : M) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H : ℕ)

def nativeSourceQueryMacro (u : ℕ) (l : Option (GaussianStackIndex Unit u))
    (hl : sourceQueryClock u l < H*L) : Fin (H+1) :=
  ⟨sourceQueryClock u l/L,(nativeMacro_lt_horizon hL H _ hl).trans (Nat.lt_succ_self H)⟩

omit [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)] in
theorem nativePriorBlockIndex_full (u : ℕ) (hu : u < H*L) (hp : 0 < u/L)
    (q : (m : M) → P m) :
    sourceStackPrefixIndex u (H*L) hu.le (nativePriorBlockIndex ord hL u hp q) =
      nativeHorizonBlockIndex ord H ⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩ q := by
  apply sourceStackClock_injective (H*L)
  rw [sourceStackPrefixIndex_clock,nativePriorBlockIndex_clock,nativeHorizonBlockIndex_clock]

theorem nativeSerializedField_full_readout (u : ℕ) (hu : u < H*L) (hp : 0 < u/L)
    (n : M) (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L))) :
    nativeSerializedField C n (Θ (u/L-1) n) (nativePriorBlockIndex ord hL u hp)
        (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu.le x) =
      nativePopulationField (fun t => Θ t n) H
        ⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩
        (nativeSourceResidualReadout ord C n H x) := by
  change nativeMatrixOperator (Θ (u/L-1) n)
      ((WithLp.equiv 2 (P n → ℝ)).symm (fun b => x (Sum.inl (Sum.inl b)))) +
        nativeCoreAnswerReadout C n (nativePriorBlockIndex ord hL u hp)
          (fun r => x (Sum.inr (sourceStackPrefixIndex u (H*L) hu.le r))) = _
  ext a
  rw [PiLp.add_apply,nativeMatrixOperator_apply,nativeCoreAnswerReadout_complement,
    nativePopulationField_apply,nativeSourceResidualReadout_field]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [nativePriorBlockIndex_full ord hL H u hu hp]

theorem nativeNewMicroQuery_full_readout (u : ℕ) (hu : u < H*L) (n : M)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L))) :
    nativeNewMicroQuery ord hL C Θ K f H u n
        (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu.le x) =
      nativePopulationIterate (f n) (fun t => Θ t n) (fun t => K t n) H
        ⟨u/L,(nativeMacro_lt_horizon hL H u hu).trans (Nat.lt_succ_self H)⟩
        (nativeSourceResidualReadout ord C n H x) (nativeMicroChannel ord hL u n) := by
  by_cases hp : 0 < u/L
  · have hread : nativePopulationIterate (f n) (fun t => Θ t n) (fun t => K t n) H
        ⟨u/L,(nativeMacro_lt_horizon hL H u hu).trans (Nat.lt_succ_self H)⟩
        (nativeSourceResidualReadout ord C n H x) =
      f n (u/L-1) (nativePopulationField (fun t => Θ t n) H
        ⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩
        (nativeSourceResidualReadout ord C n H x)) (K (u/L-1) n) :=
        dif_neg (Nat.ne_of_gt hp)
    rw [hread]
    simp only [nativeNewMicroQuery,hu,if_true,dif_pos hp,nativeSerializedQuery]
    rw [nativeSerializedField_full_readout ord hL C Θ H u hu hp]
  · have hz : u/L = 0 := Nat.eq_zero_of_not_pos hp
    simp only [nativeNewMicroQuery,hu,if_true,dif_neg hp,
      nativePopulationIterate,dif_pos hz]
    rfl

theorem nativeSourceQueries_full_readout (u : ℕ) (hu : u ≤ H*L) (n : M)
    (l : Option (GaussianStackIndex Unit u)) (hl : sourceQueryClock u l < H*L)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit (H*L))) :
    nativeSourceQueries ord hL C Θ K f H u n l
        (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu x) =
      nativePopulationIterate (f n) (fun t => Θ t n) (fun t => K t n) H
        (nativeSourceQueryMacro hL H u l hl) (nativeSourceResidualReadout ord C n H x)
        (nativeMicroChannel ord hL (sourceQueryClock u l) n) := by
  rw [nativeSourceQueries,sourceQueryFamilyLift_clock_readout,sourceChronologicalRestrict_comp]
  exact nativeNewMicroQuery_full_readout ord hL C Θ K f H _ hl n x

end Readout
end AmpLean
