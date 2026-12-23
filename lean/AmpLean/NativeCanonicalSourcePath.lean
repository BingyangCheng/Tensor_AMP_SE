import AmpLean.NativeSourcePathField
import AmpLean.NativeSourceDecodedState
import AmpLean.NativeCanonicalSourcePathReaction

/-! Same-tensor finite-path identification. Actual source queries and
canonical scalar reactions yield the native population-coefficient oracle,
including every saved field and the final denoised iterate. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 4200000

section Path
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Nonempty (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ m, 0 ≤ lam m)
    (hscale : α = nativeSparseReactionScale g lam)
    (ν : ℝ) (hν : 0 < ν)
    (G : (Fin p → ((m : Fin p) × I m)) → ℝ) (A X₀ : NativeArrays I P)

include hlam hscale hν

theorem nativeCanonicalSourceDecodedField (t : Fin H) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    nativeSourceDecodedField ord hL C z.mean z.covarianceInput f H β γ G A X₀ t =
      fun n => nativeOracleField z.mean (nativePopulationReactionMatrices C α η f z hη hf) A
        (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
          (nativeModeGaussianField C ν (nativeOrbitGaussian I G))) t.val
        (nativeSourceDecodedState ord hL C z.mean z.covarianceInput f H β γ G A X₀ t.castSucc) n := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H
  let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ
  let γ : (Fin p → ((m : Fin p) × I m)) → ℝ :=
    fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)
  let path := sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
    Sigma.fst β γ G (A,X₀)
  let s := nativeSourceDecodedState ord hL C z.mean z.covarianceInput f H β γ G A X₀ t.castSucc
  let Ω := nativePopulationReactionMatrices C α η f z hη hf
  funext n i b
  have hc : nativeCoreAnswerReadout C n id
      (fun r => sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
        Sigma.fst β (nativeMicroTime L ord t.val r) (path (nativeMicroTime L ord t.val r)) ⟨n,i⟩) =
      nativeMatrixOperator (Ω t.val n) (nativeRow (s.previous n) i) := by
    by_cases ht : t.val = 0
    · have hz (r : (m : Fin p) → P m) :
        sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
          Sigma.fst β (nativeMicroTime L ord t.val r) (path (nativeMicroTime L ord t.val r)) ⟨n,i⟩ = 0 :=
        nativeCanonicalSourcePathCorrection_initial ord hL C α hα η f hη H hf g lam G A X₀
          (nativeMicroTime L ord t.val r) (by rw [nativeMicroTime_div]; exact ht) n i
      simp_rw [hz]
      rw [show (fun _ : (m : Fin p) → P m => (0 : ℝ)) = 0 from rfl,map_zero]
      ext a
      simp [s,nativeSourceDecodedState,ht,nativeMatrixOperator_apply,nativeRow]
    · have hp : 0 < t.val := Nat.pos_of_ne_zero ht
      have hm (r : (m : Fin p) → P m) :
          sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
            Sigma.fst β (nativeMicroTime L ord t.val r) (path (nativeMicroTime L ord t.val r)) ⟨n,i⟩ =
          ∑ q : (m : Fin p) → P m,
            nativeSourceDecodedIterate ord hL C z.mean z.covarianceInput f H β γ G A X₀
              ⟨t.val-1,by omega⟩ n i (q n) *
            nativePrimitiveReaction C α
              (fun m => nativeStateMoment (nativePopulationStateLaws η f z hη hf t.val m) 1 2)
              (fun m => nativeStatePopulationJacobian f z.covarianceInput t.val m
                (nativePopulationStateLaws η f z hη hf t.val m)) n r q :=
        nativeCanonicalSourcePathCorrection_macro ord hL C α hα η f hη H hf
          g lam hlam hscale G A X₀ t hp r n i
      simp_rw [hm]
      change _ = nativeMatrixOperator (Ω t.val n)
        (nativeRow ((if h : t.val = 0 then 0 else
          nativeSourceDecodedIterate ord hL C z.mean z.covarianceInput f H β γ G A X₀
            ⟨t.val-1,by omega⟩) n) i)
      rw [dif_neg ht]
      exact nativePrimitiveReaction_core_action C α _ _ n
        (nativeRow (nativeSourceDecodedIterate ord hL C z.mean z.covarianceInput f H β γ G A X₀
          ⟨t.val-1,by omega⟩ n) i)
  have hcb := congrArg (fun x : EuclideanSpace ℝ (P n) => x b) hc
  change nativeCoreAnswerReadout C n id
      (fun r => sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
        Sigma.fst β (nativeMicroTime L ord t.val r) (path (nativeMicroTime L ord t.val r)) ⟨n,i⟩) b =
      nativeMatrixOperator (Ω t.val n) (nativeRow (s.previous n) i) b at hcb
  rw [nativeCoreAnswerReadout_complement,nativeMatrixOperator_apply] at hcb
  change (∑ r : (m : {m : Fin p // m ≠ n}) → P m,
      C ((Equiv.piSplitAt n P).symm (b,r)) *
        sourceCausalReaction (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
          Sigma.fst β (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))
          (path (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))) ⟨n,i⟩) =
      nativeRightMultiply (s.previous n) (Ω t.val n) i b at hcb
  rw [nativeSourceDecodedField_corrected_block]
  simp only [sourceCorrectedResponse,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [nativeSourcePath_raw_core ord hL C z.mean z.covarianceInput f H β g ν hν G A X₀,hcb]
  exact (add_sub_assoc _ _ _).symm

theorem nativeCanonicalSourceDecodedPath (t : Fin (H+1)) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    nativeSourceDecodedState ord hL C z.mean z.covarianceInput f H β γ G A X₀ t =
      nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput A X₀
        (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
          (nativeModeGaussianField C ν (nativeOrbitGaussian I G))) t.val := by
  dsimp only
  apply nativeSourceDecodedState_path_of_fields
  intro s
  exact nativeCanonicalSourceDecodedField ord hL C α hα η f hη H hf g lam hlam hscale ν hν G A X₀ s

theorem nativeCanonicalSourceTrajectoryRow (n : Fin p) (i : I n) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H;
    let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H;
    let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    nativeSourceTrajectoryReadout ord C n H
      (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n)
      (nativeSourcePathRow ord hL C z.mean z.covarianceInput f H β γ G A X₀ n i) =
      nativeTrajectoryRow A
        (nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput A X₀
          (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
            (nativeModeGaussianField C ν (nativeOrbitGaussian I G)))) n H i := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H
  let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ
  let γ : (Fin p → ((m : Fin p) × I m)) → ℝ :=
    fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)
  have hp := nativeCanonicalSourceDecodedPath ord hL C α hα η f hη H hf
    g lam hlam hscale ν hν G A X₀
  ext c
  cases c with
  | inl a =>
    rw [nativeSourceTrajectoryReadout,nativePopulationTrajectory_planted,nativeSourceResidualReadout_static]
    change nativeSourcePathRow ord hL C z.mean z.covarianceInput f H β γ G A X₀ n i
      (Sum.inl (Sum.inl a)) = A n i a
    rw [nativeSourcePathRow,sourcePathRow_static,nativeSourceStaticRows_mode]
    rfl
  | inr c =>
    cases c with
    | inl sa =>
      rw [nativeSourceTrajectoryReadout,nativePopulationTrajectory_iterate]
      exact congrArg (fun w : NativeAMPState I P => w.current n i sa.2) (hp sa.1)
    | inr sa =>
      rw [nativeSourceTrajectoryReadout,nativePopulationTrajectory_field]
      have h := congrArg (fun w : NativeAMPState I P => w.previousField n i sa.2)
        (hp ⟨sa.1.val+1,by omega⟩)
      simpa only [nativeSourceDecodedState,Fin.val_mk,
        dif_neg (by omega : sa.1.val+1 ≠ 0),Nat.add_sub_cancel] using h

end Path
end AmpLean
