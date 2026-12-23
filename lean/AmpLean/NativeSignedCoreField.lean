import AmpLean.NativeEmbeddingScale

/-! Channel-index scalar queries recover the full vector Gaussian field
through signed core weights. Every equality is pointwise in the tensor
and the iterates; adaptive queries need no frozen-array independence. -/

namespace AmpLean
set_option maxHeartbeats 2200000

section SignedCore
variable {M : Type*} {I P : M → Type*} [Fintype M] [DecidableEq M]
    [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]
    [∀ m, DecidableEq (I m)]

def nativeChannelQuery (X : (m : M) → I m → P m → ℝ)
    (r : (m : M) → P m) (i : (m : M) × I m) : ℝ :=
  X i.1 i.2 (r i.1)

omit [Fintype M] [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]
    [∀ m, DecidableEq (I m)] in
theorem nativeChannelQuery_complement
    (X : (m : M) → I m → P m → ℝ) (n : M) (a : P n)
    (r : (m : {m : M // m ≠ n}) → P m) (m : {m : M // m ≠ n}) (j : I m) :
    nativeChannelQuery X ((Equiv.piSplitAt n P).symm (a,r)) ⟨m.1,j⟩ = X m j (r m) := by
  simp [nativeChannelQuery,Equiv.piSplitAt,m.property]

omit [∀ m, DecidableEq (I m)] in
theorem nativeSignedCore_scalar_combination
    (C : ((m : M) → P m) → ℝ) (ν : ℝ) (G : ((m : M) → I m) → ℝ)
    (X : (m : M) → I m → P m → ℝ) (n : M) (i₀ : I n) (a : P n) :
    (Real.sqrt ν)⁻¹ * ∑ r : (m : {m : M // m ≠ n}) → P m,
      C ((Equiv.piSplitAt n P).symm (a,r)) *
        nativeRectangularScalarField I G
          (nativeChannelQuery X ((Equiv.piSplitAt n P).symm (a,r))) n i₀ =
      nativeGaussianField (nativeModeCore C n) ν (fun m => X m)
        (fun i => G ((Equiv.piSplitAt n I).symm i)) i₀ a := by
  unfold nativeRectangularScalarField nativeGaussianField nativeCoreFeature nativeModeCore
  simp_rw [nativeChannelQuery_complement]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro i hi
  ring

end SignedCore

section EmbeddedSignedCore
variable {p : ℕ} {I P : Fin p → Type*}
    [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]
    [∀ m, DecidableEq (I m)] [∀ m, Nonempty (I m)]

theorem nativeEmbeddedSourceField_signed_core
    (C : ((m : Fin p) → P m) → ℝ) (ν : ℝ) (hν : 0 < ν)
    (G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (X : (m : Fin p) → I m → P m → ℝ) (n : Fin p) (i₀ : I n) (a : P n) :
    (∑ r : (m : {m : Fin p // m ≠ n}) → P m,
      C ((Equiv.piSplitAt n P).symm (a,r)) *
        ((finiteSourceResponseMatrix
          (fun i (_ : Unit) => nativeChannelQuery X ((Equiv.piSplitAt n P).symm (a,r)) i)
          (fun w => nativeDistinctModeInteraction
            (nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
              (fun m => (w m).1))).mulVec G ((),⟨n,i₀⟩))) =
      nativeGaussianField (nativeModeCore C n) ν (fun m => X m)
        (fun i => nativeOrbitGaussian I G ((Equiv.piSplitAt n I).symm i)) i₀ a := by
  simp_rw [nativeEmbeddedSourceField_finite_scale I ν hν]
  rw [← nativeSignedCore_scalar_combination]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem nativeEmbeddedSourceField_signed_original {Ω : Type*}
    (C : ((m : Fin p) → P m) → ℝ) (ν : ℝ) (hν : 0 < ν)
    (G : Ω → ((m : Fin p) → I m) → ℝ)
    (z : Ω × ((Fin p → ((m : Fin p) × I m)) → ℝ))
    (X : (m : Fin p) → I m → P m → ℝ) (n : Fin p) (i₀ : I n) (a : P n) :
    (∑ r : (m : {m : Fin p // m ≠ n}) → P m,
      C ((Equiv.piSplitAt n P).symm (a,r)) *
        ((finiteSourceResponseMatrix
          (fun i (_ : Unit) => nativeChannelQuery X ((Equiv.piSplitAt n P).symm (a,r)) i)
          (fun w => nativeDistinctModeInteraction
            (nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
              (fun m => (w m).1))).mulVec (nativeEmbeddedNoise I G z) ((),⟨n,i₀⟩))) =
      nativeGaussianField (nativeModeCore C n) ν (fun m => X m)
        (fun i => G z.1 ((Equiv.piSplitAt n I).symm i)) i₀ a := by
  rw [nativeEmbeddedSourceField_signed_core C ν hν,nativeEmbeddedNoise_recover]

end EmbeddedSignedCore
end AmpLean
