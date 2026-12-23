import AmpLean.NativeSourceQueryMomentIdentification
import AmpLean.NativeSparsePopulationReaction

/-! The constructed primitive source factors satisfy the actual source
population covariance recursion at every micro clock within the horizon.
The query moments and sparse interaction gradient are derived internally. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2800000

section Covariance
variable {p : ℕ} {P : Fin p → Type*}
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))

def nativeSourceQueryPosition (u : ℕ) (l : Option (GaussianStackIndex Unit u))
    (hl : sourceQueryClock u l < H*L) : Fin H × ((m : Fin p) → P m) :=
  (⟨sourceQueryClock u l/L,nativeMacro_lt_horizon hL H _ hl⟩,
    nativeMicroChannel ord hL (sourceQueryClock u l))

omit [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)] in
theorem nativeSourceQueryPosition_answer (u : ℕ) (hu : u < H*L)
    (l : Option (GaussianStackIndex Unit u)) :
    sourceStackPrefixIndex (u+1) (H*L) (Nat.succ_le_of_lt hu)
        (sourceNewQueryIndex (GaussianStackIndex Unit u) l) =
      nativeHorizonBlockIndex ord H
        (nativeSourceQueryPosition ord hL H u l ((sourceQueryClock_le u l).trans_lt hu)).1
        (nativeSourceQueryPosition ord hL H u l ((sourceQueryClock_le u l).trans_lt hu)).2 := by
  apply sourceStackClock_injective (H*L)
  rw [sourceStackPrefixIndex_clock,nativeHorizonBlockIndex_clock]
  change sourceStackClock (u+1) (sourceNewQueryIndex (GaussianStackIndex Unit u) l) =
    nativeMicroTime L ord (sourceQueryClock u l/L) (nativeMicroChannel ord hL (sourceQueryClock u l))
  rw [nativeMicroTime_decode]
  cases l <;> rfl

theorem nativeConstructedSourcePrefixFactor_next_covariance (u : ℕ) (hu : u < H*L)
    (n : Fin p) (l k : Option (GaussianStackIndex Unit u)) :
    let A := nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf (u+1) (Nat.succ_le_of_lt hu) n;
    (A*A.transpose) (sourceNewQueryIndex (GaussianStackIndex Unit u) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit u) k) =
      nativePrimitiveGaussianCovariance α (nativeConstructedPrimitiveGram C α hα η f hη H hf) n
        (nativeSourceQueryPosition ord hL H u l ((sourceQueryClock_le u l).trans_lt hu))
        (nativeSourceQueryPosition ord hL H u k ((sourceQueryClock_le u k).trans_lt hu)) := by
  dsimp only
  let A := nativePrimitiveSourceFactor ord hL H α
    (nativeConstructedPrimitiveGram C α hα η f hη H hf) n
  change (A*A.transpose)
    (sourceStackPrefixIndex (u+1) (H*L) (Nat.succ_le_of_lt hu) (sourceNewQueryIndex _ l))
    (sourceStackPrefixIndex (u+1) (H*L) (Nat.succ_le_of_lt hu) (sourceNewQueryIndex _ k)) = _
  rw [nativeSourceQueryPosition_answer ord hL H u hu,nativeSourceQueryPosition_answer ord hL H u hu]
  exact nativePrimitiveSourceFactor_covariance ord hL H α _ n (hα n)
    (nativeConstructedPrimitiveGram_posSemidef C α hα η f hη H hf) _ _ _ _

theorem nativeConstructedSourcePrefixFactor_covariance_recursion
    (g : ℝ) (lam : Fin p → ℝ) (hscale : α = nativeSparseReactionScale g lam)
    (u : ℕ) (hu : u < H*L) (n : Fin p) (l k : Option (GaussianStackIndex Unit u)) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let A := nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf (u+1) (Nat.succ_le_of_lt hu) n;
    (A*A.transpose) (sourceNewQueryIndex (GaussianStackIndex Unit u) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit u) k) =
      sourceFullMomentKernel (nativeDistinctModeInteraction g)
        (sourceGaussianQueryOverlap η
          (nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu.le) lam
          (nativeSourceQueries ord hL C z.mean z.covarianceInput f H u)) n l k := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let q := fun m : Fin p => nativePopulationIterateGram η f z m
    (nativeSourceQueryMacro hL H u l ((sourceQueryClock_le u l).trans_lt hu),
      nativeMicroChannel ord hL (sourceQueryClock u l) m)
    (nativeSourceQueryMacro hL H u k ((sourceQueryClock_le u k).trans_lt hu),
      nativeMicroChannel ord hL (sourceQueryClock u k) m)
  have hQ : sourceGaussianQueryOverlap η
        (nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu.le) lam
        (nativeSourceQueries ord hL C z.mean z.covarianceInput f H u) l k =
      fun m => lam m*q m := by
    funext m
    exact nativeConstructedSourceQueryOverlap ord hL C α hα η f hη H hf lam u hu.le m l k
      ((sourceQueryClock_le u l).trans_lt hu) ((sourceQueryClock_le u k).trans_lt hu)
  rw [nativeConstructedSourcePrefixFactor_next_covariance ord hL C α hα η f hη H hf u hu]
  change nativePrimitiveGaussianCovariance α _ n _ _ =
    speciesCovarianceGradient (nativeDistinctModeInteraction g) _ n
  rw [hQ,nativeSparseCovariance_weighted_gradient]
  have hp : (∏ m : {m : Fin p // m ≠ n}, q m) = ∏ m ∈ Finset.univ.erase n, q m := by
    exact (Finset.prod_subtype (Finset.univ.erase n) (by simp) q).symm
  change α n * (∏ m : {m : Fin p // m ≠ n}, q m) = nativeSparseReactionScale g lam n * _
  rw [hscale,hp]

end Covariance
end AmpLean
