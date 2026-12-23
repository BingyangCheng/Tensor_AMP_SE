import AmpLean.NativeCanonicalSourceQueryMoments
import AmpLean.NativeCanonicalSourceJacobian
import AmpLean.NativePopulationMixedMoments
import AmpLean.NativePopulationMomentMatch

/-! Actual canonical source reactions equal the native primitive reactions.
Both expected derivative and mixed-time overlap are proved from the source
population law; no coefficient-matching condition remains. Core-weighting
therefore gives the population reaction matrix used by native AMP transfer. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3400000

section Reaction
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

theorem nativeCanonicalSourceReaction_previous (u : ℕ) (hu : u < H*L) (hp : 0 < u/L)
    (n : Fin p) (q : (m : Fin p) → P m) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ u
        (nativePriorBlockIndex ord hL u hp q) n =
      nativePrimitiveReaction C α
        (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf (u/L) m) 1 2)
        (fun m => nativeStatePopulationJacobian f z.covarianceInput (u/L) m
          (nativePopulationStateLaws η f z hη hf (u/L) m)) n
        (nativeMicroChannel ord hL u) q := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let A := sourcePopulationFactor η (nativeDistinctModeInteraction g) lam φ u
  let Q := fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf (u/L) m) 1 2
  have ht : u/L ≤ H := (nativeMacro_lt_horizon hL H u hu).le
  have hQ : ∀ m, sourceGaussianQueryOverlap η A lam (φ u) none
      (some (nativePriorBlockIndex ord hL u hp q)) m =
        lam m*Q m (q m,nativeMicroChannel ord hL u m) := by
    intro m
    rw [nativeCanonicalSourceQueryOverlap_previous ord hL C α hα η f hη H hf
      g lam hlam hscale u hu hp m q]
    dsimp only [Q]
    rw [nativePopulationStateMoment_previous_current η f z hη hf m (u/L) ht hp]
    rfl
  have h := nativeMicroSourceReaction_previous ord hL C z.mean z.covarianceInput f H u η A
    g lam hu hp n q Q hQ
  have hJ : nativeMicroJacobianMoment ord hL C z.mean z.covarianceInput f u η A hp =
      fun m => nativeStatePopulationJacobian f z.covarianceInput (u/L) m
        (nativePopulationStateLaws η f z hη hf (u/L) m) := by
    funext m
    rw [nativeCanonicalSourceMicroJacobian ord hL C α hα η f hη H hf g lam hlam hscale u hu hp m,
      nativePopulationStateJacobian_integral η f z hη hf m (u/L) ht hp]
  rw [← hscale,hJ] at h
  exact h

theorem nativeCanonicalSourceReaction_macro (t : Fin H) (hp : 0 < t.val)
    (n : Fin p) (r q : (m : Fin p) → P m) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ
        (nativeMicroTime L ord t.val r)
        (nativePriorBlockIndex ord hL (nativeMicroTime L ord t.val r)
          (by rw [nativeMicroTime_div]; exact hp) q) n =
      nativePrimitiveReaction C α
        (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf t.val m) 1 2)
        (fun m => nativeStatePopulationJacobian f z.covarianceInput t.val m
          (nativePopulationStateLaws η f z hη hf t.val m)) n r q := by
  dsimp only
  have hu : nativeMicroTime L ord t.val r < H*L := by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr t.isLt)
    dsimp only [nativeMicroTime]
    nlinarith [(ord r).isLt]
  have hpos : 0 < nativeMicroTime L ord t.val r/L := by
    rw [nativeMicroTime_div]
    exact hp
  have h := nativeCanonicalSourceReaction_previous ord hL C α hα η f hη H hf g lam hlam hscale
    (nativeMicroTime L ord t.val r) hu hpos n q
  simpa only [nativeMicroTime_div,nativeMicroChannel_time] using h

theorem nativeCanonicalSourceReaction_core_matrix (t : Fin H) (hp : 0 < t.val)
    (n : Fin p) (a b : P n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    (∑ r : (m : {m : Fin p // m ≠ n}) → P m,
      ∑ q : (m : {m : Fin p // m ≠ n}) → P m,
        C ((Equiv.piSplitAt n P).symm (b,r)) *
          sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ
            (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))
            (nativePriorBlockIndex ord hL
              (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))
              (by rw [nativeMicroTime_div]; exact hp)
              ((Equiv.piSplitAt n P).symm (a,q))) n) =
      nativePopulationReactionMatrices C α η f z hη hf t.val n (a,b) := by
  dsimp only
  simp_rw [nativeCanonicalSourceReaction_macro ord hL C α hα η f hη H hf g lam hlam hscale t hp]
  exact nativePrimitiveReaction_core_weighted C α _ _ n a b

end Reaction
end AmpLean
