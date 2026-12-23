import AmpLean.NativeSignedCoreField
import AmpLean.NativeScaledOracle
import AmpLean.SourceUniformField

/-! The fixed-interaction source field is literally the scaled native
Gaussian operator used by the transfer theorem. These are pointwise
operator identities; the population reaction identification is separate. -/

namespace AmpLean
set_option maxHeartbeats 2000000

theorem sourceResponseMatrix_amplitude_smul {p : ℕ} {D R : Type*}
    [Fintype D] [DecidableEq D] (F : Matrix D R ℝ)
    (γ : (Fin p → D) → ℝ) (c : ℝ) :
    finiteSourceResponseMatrix F (fun w => c * γ w) = c • finiteSourceResponseMatrix F γ := by
  ext r w
  simp only [finiteSourceResponseMatrix,Matrix.smul_apply,smul_eq_mul,sourceResponseMatrix]
  ring

theorem nativeDistinctModeInteraction_smul {M : Type*} [Fintype M] [DecidableEq M]
    (g c : ℝ) :
    nativeDistinctModeInteraction (M := M) (c*g) =
      fun τ => c * nativeDistinctModeInteraction g τ := by
  classical
  funext τ
  unfold nativeDistinctModeInteraction
  split_ifs <;> ring

theorem nativeSourceInteractionScale_pos (p : ℕ) (L ν : ℝ) (hL : 0 < L) (hν : 0 < ν) :
    0 < nativeSourceInteractionScale p L ν := by
  unfold nativeSourceInteractionScale
  apply Real.sqrt_pos.mpr
  exact div_pos (pow_pos hL _) (mul_pos (by exact_mod_cast Nat.factorial_pos p) hν)

section FixedInteraction
variable {p : ℕ} {I P : Fin p → Type*}
    [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]
    [∀ m, DecidableEq (I m)] [∀ m, Nonempty (I m)]

theorem nativeEmbeddedSourceField_fixed_scalar (g ν : ℝ) (hν : 0 < ν)
    (G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (x : ((m : Fin p) × I m) → ℝ) (n : Fin p) (i₀ : I n) :
    ((finiteSingleSourceQuery x
      (fun w => nativeDistinctModeInteraction g (fun m => (w m).1))).mulVec G ⟨n,i₀⟩) =
      (g / nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν) *
        ((Real.sqrt ν)⁻¹ * nativeRectangularScalarField I (nativeOrbitGaussian I G) x n i₀) := by
  have hi : nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν ≠ 0 :=
    ne_of_gt (nativeSourceInteractionScale_pos p _ ν (nativeSourceAmbient_pos I n) hν)
  have hg : g = (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν) *
      nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν :=
    (div_mul_cancel₀ g hi).symm
  change (finiteSourceResponseMatrix (fun i (_ : Unit) => x i)
    (fun w => nativeDistinctModeInteraction g (fun m => (w m).1))).mulVec G ((),⟨n,i₀⟩) = _
  conv_lhs => rw [hg,nativeDistinctModeInteraction_smul]
  rw [sourceResponseMatrix_amplitude_smul,Matrix.smul_mulVec_assoc]
  change (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν) *
    ((finiteSourceResponseMatrix (fun i (_ : Unit) => x i)
      (fun w => nativeDistinctModeInteraction
        (nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
        (fun m => (w m).1))).mulVec G ((),⟨n,i₀⟩)) = _
  rw [nativeEmbeddedSourceField_finite_scale I ν hν]

theorem nativeEmbeddedSourceField_fixed_signed {Ω : Type*}
    (C : ((m : Fin p) → P m) → ℝ) (g ν : ℝ) (hν : 0 < ν)
    (G : Ω → ((m : Fin p) → I m) → ℝ)
    (z : Ω × ((Fin p → ((m : Fin p) × I m)) → ℝ))
    (X : NativeArrays I P) (n : Fin p) (i₀ : I n) (a : P n) :
    (∑ r : (m : {m : Fin p // m ≠ n}) → P m,
      C ((Equiv.piSplitAt n P).symm (a,r)) *
        ((finiteSingleSourceQuery
          (nativeChannelQuery X ((Equiv.piSplitAt n P).symm (a,r)))
          (fun w => nativeDistinctModeInteraction g (fun m => (w m).1))).mulVec
            (nativeEmbeddedNoise I G z) ⟨n,i₀⟩)) =
      nativeScaledOperator
        (g / nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
        (nativeModeGaussianField C ν (G z.1)) X n i₀ a := by
  simp_rw [nativeEmbeddedSourceField_fixed_scalar g ν hν,nativeEmbeddedNoise_recover]
  change _ = (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν) *
    nativeGaussianField (nativeModeCore C n) ν (fun m => X m)
      (fun i => G z.1 ((Equiv.piSplitAt n I).symm i)) i₀ a
  rw [← nativeSignedCore_scalar_combination]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

end FixedInteraction
end AmpLean
