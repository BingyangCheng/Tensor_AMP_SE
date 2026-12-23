import AmpLean.NativeSourcePathReadout
import AmpLean.NativePreviousBlockSum
import AmpLean.NativeCanonicalSourceReaction

/-! Onsager corrections along the actual finite source path. Off-block
coefficients vanish, and the surviving saved queries are the previous
native iterate channels. No finite-path matching premise is assumed. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3400000

section Path
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ m, 0 ≤ lam m)
    (hscale : α = nativeSparseReactionScale g lam)
    (G : (Fin p → ((m : Fin p) × I m)) → ℝ) (A X₀ : NativeArrays I P)

theorem nativeCanonicalSourcePathCorrection_initial (u : ℕ) (hzero : u/L = 0)
    (n : Fin p) (i : I n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ;
    sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β u
      (sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β
        (fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)) G (A,X₀) u) ⟨n,i⟩ = 0 := by
  dsimp only
  unfold sourceCausalReaction
  apply Finset.sum_eq_zero
  intro r _
  rw [show sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam
    (nativeSourceQueries ord hL C _ _ f H) (nativeSourceQueryDerivatives ord hL C _ _ f H) u r n = 0 from
    nativeMicroSourceReaction_initial ord hL C _ _ f H u η _ g lam hzero n r]
  exact mul_zero _

include hlam hscale

theorem nativeCanonicalSourcePathCorrection_previous (u : ℕ) (hu : u < H*L) (hp : 0 < u/L)
    (n : Fin p) (i : I n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β u
      (sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β γ G (A,X₀) u)
        ⟨n,i⟩ =
      ∑ q : (m : Fin p) → P m,
        nativeSourceDecodedIterate ord hL C z.mean z.covarianceInput f H β γ G A X₀
          ⟨u/L-1,by have ht := nativeMacro_lt_horizon hL H u hu; omega⟩ n i (q n) *
        nativePrimitiveReaction C α
          (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf (u/L) m) 1 2)
          (fun m => nativeStatePopulationJacobian f z.covarianceInput (u/L) m
            (nativePopulationStateLaws η f z hη hf (u/L) m)) n (nativeMicroChannel ord hL u) q := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H
  let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ
  let γ : (Fin p → ((m : Fin p) × I m)) → ℝ :=
    fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)
  let path := sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
    Sigma.fst β γ G (A,X₀)
  change (∑ r, sourceHistoryQueries (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) u
    (path u) ⟨n,i⟩ r * β u r n) = _
  rw [nativePreviousBlock_sum ord hL u hp _ (by
    intro r hr
    have hz : β u r n = 0 :=
      nativeMicroSourceReaction_other_blocks ord hL C z.mean z.covarianceInput f H u η _
        g lam hu hp n r hr
    rw [hz,mul_zero])]
  apply Finset.sum_congr rfl
  intro q _
  have hs := congrFun (nativeSourcePath_savedQuery ord hL C z.mean z.covarianceInput f H
    β γ G A X₀ u hu.le (nativePriorBlockIndex ord hL u hp q)) ⟨n,i⟩
  simp only [nativePriorBlockIndex_clock,nativeMicroTime_div,nativeMicroChannel_time,
    nativeChannelQuery] at hs
  have hc : β u (nativePriorBlockIndex ord hL u hp q) n = _ :=
    nativeCanonicalSourceReaction_previous ord hL C α hα η f hη H hf g lam hlam hscale u hu hp n q
  rw [hc]
  exact congrArg (fun x : ℝ => x *
    nativePrimitiveReaction C α
      (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf (u/L) m) 1 2)
      (fun m => nativeStatePopulationJacobian f z.covarianceInput (u/L) m
        (nativePopulationStateLaws η f z hη hf (u/L) m)) n (nativeMicroChannel ord hL u) q) hs

theorem nativeCanonicalSourcePathCorrection_macro (t : Fin H) (hp : 0 < t.val)
    (r : (m : Fin p) → P m) (n : Fin p) (i : I n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β
      (nativeMicroTime L ord t.val r)
      (sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β γ G (A,X₀)
        (nativeMicroTime L ord t.val r)) ⟨n,i⟩ =
      ∑ q : (m : Fin p) → P m,
        nativeSourceDecodedIterate ord hL C z.mean z.covarianceInput f H β γ G A X₀
          ⟨t.val-1,by omega⟩ n i (q n) *
        nativePrimitiveReaction C α
          (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf t.val m) 1 2)
          (fun m => nativeStatePopulationJacobian f z.covarianceInput t.val m
            (nativePopulationStateLaws η f z hη hf t.val m)) n r q := by
  have hu : nativeMicroTime L ord t.val r < H*L := by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr t.isLt)
    dsimp only [nativeMicroTime]
    nlinarith [(ord r).isLt]
  have hpos : 0 < nativeMicroTime L ord t.val r/L := by rw [nativeMicroTime_div]; exact hp
  have h := nativeCanonicalSourcePathCorrection_previous ord hL C α hα η f hη H hf
    g lam hlam hscale G A X₀ (nativeMicroTime L ord t.val r) hu hpos n i
  simpa only [nativeMicroTime_div,nativeMicroChannel_time] using h

end Path
end AmpLean
