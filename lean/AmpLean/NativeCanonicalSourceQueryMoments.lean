import AmpLean.NativeCanonicalSourcePopulation

/-! Query overlaps of the actual canonical source population are native
cross-time iterate moments. The previous-current orientation is recovered
by commutativity of the scalar row product, without transposing Q. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2800000

theorem nativeMicroChannel_time {M : Type*} {P : M → Type*} {L : ℕ}
    (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (t : ℕ) (r : (m : M) → P m) :
    nativeMicroChannel ord hL (nativeMicroTime L ord t r) = r := by
  apply ord.injective
  apply Fin.ext
  simp only [nativeMicroChannel,Equiv.apply_symm_apply,nativeMicroTime_mod]

section Moments
variable {p : ℕ} {P : Fin p → Type*}
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ m, 0 ≤ lam m)
    (hscale : α = nativeSparseReactionScale g lam)

include hlam hscale

theorem nativeCanonicalSourceQueryOverlap (u : ℕ) (hu : u ≤ H*L) (n : Fin p)
    (l k : Option (GaussianStackIndex Unit u))
    (hl : sourceQueryClock u l < H*L) (hk : sourceQueryClock u k < H*L) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    sourceGaussianQueryOverlap η (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam φ u)
      lam (φ u) l k n = lam n * nativePopulationIterateGram η f z n
        (nativeSourceQueryMacro hL H u l hl,nativeMicroChannel ord hL (sourceQueryClock u l) n)
        (nativeSourceQueryMacro hL H u k hk,nativeMicroChannel ord hL (sourceQueryClock u k) n) := by
  dsimp only
  unfold sourceGaussianQueryOverlap
  rw [nativeCanonicalSourcePopulation_prefix_law ord hL C α hα η f hη H hf g lam hlam hscale u hu n]
  exact nativeConstructedSourceQueryOverlap ord hL C α hα η f hη H hf lam u hu n l k hl hk

theorem nativeCanonicalSourceQueryOverlap_previous (u : ℕ) (hu : u < H*L) (hp : 0 < u/L)
    (n : Fin p) (q : (m : Fin p) → P m) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    sourceGaussianQueryOverlap η (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam φ u)
      lam (φ u) none (some (nativePriorBlockIndex ord hL u hp q)) n =
      lam n * nativePopulationIterateGram η f z n
        (⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩,q n)
        (⟨u/L,(nativeMacro_lt_horizon hL H u hu).trans (Nat.lt_succ_self H)⟩,
          nativeMicroChannel ord hL u n) := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  have hclock : sourceQueryClock u (some (nativePriorBlockIndex ord hL u hp q)) =
      nativeMicroTime L ord (u/L-1) q := nativePriorBlockIndex_clock ord hL u hp q
  have hprior : sourceQueryClock u (some (nativePriorBlockIndex ord hL u hp q)) < H*L :=
    (sourceQueryClock_le u _).trans_lt hu
  rw [nativeCanonicalSourceQueryOverlap ord hL C α hα η f hη H hf g lam hlam hscale
    u hu.le n none (some (nativePriorBlockIndex ord hL u hp q)) hu hprior]
  have ht : nativeSourceQueryMacro hL H u (some (nativePriorBlockIndex ord hL u hp q)) hprior =
      (⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩ : Fin (H+1)) := by
    apply Fin.ext
    simp only [nativeSourceQueryMacro,hclock,nativeMicroTime_div]
  have hch : nativeMicroChannel ord hL
      (sourceQueryClock u (some (nativePriorBlockIndex ord hL u hp q))) = q := by
    rw [hclock,nativeMicroChannel_time]
  rw [ht,hch]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

end Moments
end AmpLean
