import AmpLean.NativeSourcePathReadout
import AmpLean.NativeFixedInteractionField
import AmpLean.NativeCanonicalSourceQueryMoments

/-! The raw Gaussian part of the decoded field is the fixed-interaction
native Gaussian operator on the actual decoded iterate. The same source
tensor sample also supplies its Onsager-subtracted residual block. -/

namespace AmpLean
set_option maxHeartbeats 3200000

section Field
variable {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Nonempty (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ)
    (Θ : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : Fin p) → NativeCovariance (P n))
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H : ℕ)
    (β : (u : ℕ) → GaussianStackIndex Unit u → Fin p → ℝ)
    (g ν : ℝ) (hν : 0 < ν)
    (G : (Fin p → ((m : Fin p) × I m)) → ℝ) (A X₀ : NativeArrays I P)

include hν in
theorem nativeSourcePath_raw_core (t : Fin H) (n : Fin p) (i : I n) (b : P n) :
    let φ := nativeSourceQueries ord hL C Θ K f H;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    let path := sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
      Sigma.fst β γ G (A,X₀);
    (∑ r : (m : {m : Fin p // m ≠ n}) → P m,
      C ((Equiv.piSplitAt n P).symm (b,r)) *
        ((finiteSingleSourceQuery
          (sourceRowQueries nativeSourceStaticRows Sigma.fst φ
            (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))
            (path (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r))))) γ).mulVec G ⟨n,i⟩)) =
      nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
        (nativeModeGaussianField C ν (nativeOrbitGaussian I G))
        (nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ t.castSucc) n i b := by
  dsimp only
  let γ : (Fin p → ((m : Fin p) × I m)) → ℝ :=
    fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)
  have hq (r : (m : Fin p) → P m) :
      sourceRowQueries nativeSourceStaticRows Sigma.fst (nativeSourceQueries ord hL C Θ K f H)
        (nativeMicroTime L ord t.val r)
        (sourceCorrectedPath
          (sourceRowQueries nativeSourceStaticRows Sigma.fst (nativeSourceQueries ord hL C Θ K f H))
          Sigma.fst β γ G (A,X₀) (nativeMicroTime L ord t.val r)) =
      nativeChannelQuery
        (nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ t.castSucc) r := by
    have hu : nativeMicroTime L ord t.val r < H*L := by
      have h := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr t.isLt)
      dsimp only [nativeMicroTime]
      nlinarith [(ord r).isLt]
    simpa only [nativeMicroTime_div,nativeMicroChannel_time] using
      nativeSourcePath_newQuery ord hL C Θ K f H β γ G A X₀ (nativeMicroTime L ord t.val r) hu
  simp only [γ] at hq
  simp_rw [hq]
  simp only [Function.comp_def]
  simp_rw [nativeEmbeddedSourceField_fixed_scalar g ν hν]
  change _ = (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν) *
    nativeGaussianField (nativeModeCore C n) ν
      (fun m => nativeSourceDecodedIterate ord hL C Θ K f H β γ G A X₀ t.castSucc m)
      (fun j => nativeOrbitGaussian I G ((Equiv.piSplitAt n I).symm j)) i b
  rw [← nativeSignedCore_scalar_combination]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [γ,Function.comp_def]
  ring

omit [∀ m, Nonempty (I m)] in
theorem nativeSourceDecodedField_corrected_block (t : Fin H) (n : Fin p) (i : I n) (b : P n) :
    let φ := nativeSourceQueries ord hL C Θ K f H;
    let γ := fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w);
    let path := sourceCorrectedPath (sourceRowQueries nativeSourceStaticRows Sigma.fst φ)
      Sigma.fst β γ G (A,X₀);
    nativeSourceDecodedField ord hL C Θ K f H β γ G A X₀ t n i b =
      nativeRightMultiply (A n) (Θ t n) i b +
        ∑ r : (m : {m : Fin p // m ≠ n}) → P m,
          C ((Equiv.piSplitAt n P).symm (b,r)) *
            sourceCorrectedResponse (sourceRowQueries nativeSourceStaticRows Sigma.fst φ) Sigma.fst β γ G
              (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))
              (path (nativeMicroTime L ord t.val ((Equiv.piSplitAt n P).symm (b,r)))) ⟨n,i⟩ := by
  dsimp only
  rw [nativeSourceDecodedField,nativePopulationField_apply]
  have hs (a : P n) : nativeSourcePathResidual ord hL C Θ K f H β
      (fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)) G A X₀ n i
        (Sum.inl (Sum.inl a)) = A n i a := by
    change nativeSourcePathRow ord hL C Θ K f H β
      (fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)) G A X₀ n i
      (Sum.inl (Sum.inl a)) = _
    rw [nativeSourcePathRow,sourcePathRow_static,nativeSourceStaticRows_mode]
    rfl
  simp_rw [hs]
  congr 1
  rw [nativeSourcePathResidual,nativeSourceResidualReadout_field]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  exact sourcePathRow_response nativeSourceStaticRows Sigma.fst
    (nativeSourceQueries ord hL C Θ K f H) β
    (fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)) G (A,X₀)
    (H*L) _ _ n ⟨n,i⟩

end Field
end AmpLean
