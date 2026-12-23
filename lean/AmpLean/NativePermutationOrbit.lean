import AmpLean.GaussianOrbitProjection

/-! Exact permutation orbits for heterogeneous mode coordinates. Sigma
coordinates remember the mode label, so every rectangular index has
card(M)! distinct ordered representatives and different indices have
disjoint orbits. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section NativePermutationOrbit
variable {M : Type*} (I : M → Type*)

def nativePermutationIndex (z : ((m : M) → I m) × Equiv.Perm M) :
    M → ((m : M) × I m) :=
  fun m => ⟨z.2 m,z.1 (z.2 m)⟩

theorem nativePermutationIndex_injective : Function.Injective (nativePermutationIndex I) := by
  rintro ⟨i,σ⟩ ⟨j,τ⟩ h
  have hστ : σ = τ := by
    apply Equiv.ext
    intro m
    exact congrArg Sigma.fst (congrFun h m)
  subst τ
  apply Prod.ext
  · funext m
    apply sigma_mk_injective (i := m)
    obtain ⟨k,hk⟩ := σ.surjective m
    have hm := congrFun h k
    change (⟨σ k,i (σ k)⟩ : (m : M) × I m) = ⟨σ k,j (σ k)⟩ at hm
    rw [hk] at hm
    exact hm
  · rfl

theorem nativePermutationIndex_range (w : M → ((m : M) × I m)) :
    w ∈ Set.range (nativePermutationIndex I) ↔ Function.Bijective (fun m => (w m).1) := by
  constructor
  · rintro ⟨⟨i,σ⟩,rfl⟩
    exact σ.bijective
  · intro h
    let σ := Equiv.ofBijective (fun m => (w m).1) h
    let i : (m : M) → I m := fun m =>
      cast (congrArg I (σ.apply_symm_apply m)) (w (σ.symm m)).2
    refine ⟨(i,σ),?_⟩
    funext m
    change (⟨σ m,i (σ m)⟩ : (m : M) × I m) = w m
    apply Sigma.ext_iff.mpr
    refine ⟨rfl,?_⟩
    have hw : w (σ.symm (σ m)) = w m := congrArg w (σ.symm_apply_apply m)
    have hs : HEq (w (σ.symm (σ m))).2 (w m).2 := (Sigma.ext_iff.mp hw).2
    exact (cast_heq _ _).trans hs

variable [Fintype M] [DecidableEq M] [∀ m, Fintype (I m)]
    [∀ m, DecidableEq (I m)]

noncomputable def nativePermutationProjection :
    Matrix ((m : M) → I m) (M → ((m : M) × I m)) ℝ :=
  gaussianOrbitMatrix (nativePermutationIndex I)

theorem nativePermutationProjection_orthonormal :
    nativePermutationProjection I * (nativePermutationProjection I).transpose = 1 :=
  gaussianOrbitMatrix_orthonormal _ (nativePermutationIndex_injective I)

noncomputable def nativeOrbitGaussian (G : (M → ((m : M) × I m)) → ℝ) :
    ((m : M) → I m) → ℝ :=
  (nativePermutationProjection I).mulVec G

theorem nativeOrbitGaussian_apply (G : (M → ((m : M) × I m)) → ℝ)
    (i : (m : M) → I m) :
    nativeOrbitGaussian I G i = (Real.sqrt (Nat.factorial (Fintype.card M) : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm M, G (nativePermutationIndex I (i,σ)) := by
  rw [nativeOrbitGaussian, nativePermutationProjection, gaussianOrbitMatrix_mulVec,
    Fintype.card_perm]

theorem nativeOrbitGaussian_law :
    MeasurePreserving (nativeOrbitGaussian I)
      (standardGaussianVector (M → ((m : M) × I m)))
      (standardGaussianVector ((m : M) → I m)) :=
  gaussianOrbitMatrix_projection_law _ (nativePermutationIndex_injective I)

end NativePermutationOrbit
end AmpLean
