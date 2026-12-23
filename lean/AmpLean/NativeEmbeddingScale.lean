import AmpLean.NativeEmbeddedSourceField

/-! The finite rectangular noise scale in source Hamiltonian coordinates.
With L = sum I_n and g_I = sqrt(L^(p-1)/(p! nu)), the actual source
gradient has precisely the native 1/sqrt(nu) scalar contraction. -/

namespace AmpLean

noncomputable def nativeSourceInteractionScale (p : ℕ) (L ν : ℝ) : ℝ :=
  Real.sqrt (L^(p-1) / ((Nat.factorial p : ℝ) * ν))

theorem nativeSourceInteractionScale_nonneg (p : ℕ) (L ν : ℝ) :
    0 ≤ nativeSourceInteractionScale p L ν := Real.sqrt_nonneg _

theorem nativeSourceInteractionScale_normalization (p : ℕ)
    (L ν : ℝ) (hL : 0 < L) (hν : 0 < ν) :
    ((Real.sqrt L)^(p-1))⁻¹ *
      (nativeSourceInteractionScale p L ν * Real.sqrt (Nat.factorial p : ℝ)) =
        (Real.sqrt ν)⁻¹ := by
  have hfac : 0 < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hsp : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsf : 0 < Real.sqrt (Nat.factorial p : ℝ) := Real.sqrt_pos.mpr hfac
  have hsn : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsL := Real.sq_sqrt hL.le
  have hsF := Real.sq_sqrt hfac.le
  have hsN := Real.sq_sqrt hν.le
  have hscale : nativeSourceInteractionScale p L ν =
      (Real.sqrt L)^(p-1) / (Real.sqrt (Nat.factorial p : ℝ) * Real.sqrt ν) := by
    apply (sq_eq_sq₀ (nativeSourceInteractionScale_nonneg p L ν)
      (by positivity)).mp
    rw [nativeSourceInteractionScale,Real.sq_sqrt (by positivity),div_pow,mul_pow,
      ← pow_mul, Nat.mul_comm (p-1) 2, pow_mul,hsL,hsF,hsN]
  rw [hscale]
  field_simp

section NativeScale
variable {p : ℕ} (I : Fin p → Type*)
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Nonempty (I m)]

omit [∀ m, DecidableEq (I m)] in
theorem nativeSourceAmbient_pos (n : Fin p) :
    0 < (Fintype.card ((m : Fin p) × I m) : ℝ) := by
  letI : Nonempty ((m : Fin p) × I m) := ⟨⟨n,Classical.choice inferInstance⟩⟩
  exact_mod_cast Fintype.card_pos

theorem nativeEmbeddedSourceField_finite_scale
    (ν : ℝ) (hν : 0 < ν)
    (G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (x : ((m : Fin p) × I m) → ℝ) (n : Fin p) (i₀ : I n) :
    ((finiteSourceResponseMatrix (fun i (_ : Unit) => x i)
      (fun w => nativeDistinctModeInteraction
        (nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
        (fun m => (w m).1))).mulVec G ((),⟨n,i₀⟩)) =
      (Real.sqrt ν)⁻¹ * nativeRectangularScalarField I (nativeOrbitGaussian I G) x n i₀ := by
  rw [nativeEmbeddedSourceField_exact,nativeSourceInteractionScale_normalization p _ ν
    (nativeSourceAmbient_pos I n) hν]

theorem nativeEmbeddedSourceField_original_noise {Ω : Type*}
    (ν : ℝ) (hν : 0 < ν) (G : Ω → ((m : Fin p) → I m) → ℝ)
    (z : Ω × ((Fin p → ((m : Fin p) × I m)) → ℝ))
    (x : ((m : Fin p) × I m) → ℝ) (n : Fin p) (i₀ : I n) :
    ((finiteSourceResponseMatrix (fun i (_ : Unit) => x i)
      (fun w => nativeDistinctModeInteraction
        (nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I m)) ν)
        (fun m => (w m).1))).mulVec (nativeEmbeddedNoise I G z) ((),⟨n,i₀⟩)) =
      (Real.sqrt ν)⁻¹ * nativeRectangularScalarField I (G z.1) x n i₀ := by
  rw [nativeEmbeddedSourceField_finite_scale I ν hν,nativeEmbeddedNoise_recover]

end NativeScale
end AmpLean
