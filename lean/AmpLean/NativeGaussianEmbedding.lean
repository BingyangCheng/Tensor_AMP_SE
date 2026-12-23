import AmpLean.NativePermutationOrbit
import AmpLean.SpeciesNormalization

/-! The source noise extension and species coordinates of the actual
rectangular model. The complete planted-initial array can be used as e;
the construction preserves both its law and its dependence within modes. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section NativeGaussianEmbedding
variable {M : Type*} (I : M → Type*) [Fintype M] [DecidableEq M]
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]

noncomputable def nativeEmbeddedNoise {Ω : Type*}
    (G : Ω → ((m : M) → I m) → ℝ) :
    Ω × ((M → ((m : M) × I m)) → ℝ) → (M → ((m : M) × I m)) → ℝ :=
  gaussianExtendedNoise (nativePermutationProjection I) G

theorem nativeEmbeddedNoise_recover {Ω : Type*}
    (G : Ω → ((m : M) → I m) → ℝ)
    (z : Ω × ((M → ((m : M) × I m)) → ℝ)) :
    nativeOrbitGaussian I (nativeEmbeddedNoise I G z) = G z.1 :=
  gaussianExtendedNoise_projection _ (nativePermutationProjection_orthonormal I) G z

theorem nativeEmbeddedNoise_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ((m : M) → I m) → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector ((m : M) → I m)) :
    (μ.prod (standardGaussianVector (M → ((m : M) × I m)))).map
      (nativeEmbeddedNoise I G) = standardGaussianVector (M → ((m : M) × I m)) :=
  gaussianExtendedNoise_law μ _ (nativePermutationProjection_orthonormal I) G hG hnoise

theorem nativeEmbeddedNoise_covariate_joint_law {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → ((m : M) → I m) → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector ((m : M) → I m))
    (hind : IndepFun e G μ) :
    (μ.prod (standardGaussianVector (M → ((m : M) × I m)))).map
      (fun z => (e z.1,nativeEmbeddedNoise I G z)) =
      (μ.map e).prod (standardGaussianVector (M → ((m : M) × I m))) :=
  gaussianExtendedNoise_covariate_joint_law μ _
    (nativePermutationProjection_orthonormal I) e G he hG hnoise hind

theorem nativeEmbeddedNoise_covariate_independent {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → ((m : M) → I m) → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector ((m : M) → I m))
    (hind : IndepFun e G μ) :
    IndepFun (fun z : Ω × ((M → ((m : M) × I m)) → ℝ) => e z.1)
      (nativeEmbeddedNoise I G)
      (μ.prod (standardGaussianVector (M → ((m : M) × I m)))) :=
  gaussianExtendedNoise_covariate_independent μ _
    (nativePermutationProjection_orthonormal I) e G he hG hnoise hind

noncomputable def nativeSpeciesCoordinate (n : M) :
    I n ≃ {i : ((m : M) × I m) // i.1 = n} :=
  Equiv.ofBijective (fun j => ⟨⟨n,j⟩,rfl⟩) (by
    constructor
    · intro j k h
      exact sigma_mk_injective (congrArg Subtype.val h)
    · rintro ⟨⟨m,j⟩,hm⟩
      dsimp only at hm
      subst m
      exact ⟨j,rfl⟩)

omit [∀ m, DecidableEq (I m)] in
theorem nativeSpeciesSize (n : M) :
    sourceSpeciesSize (Sigma.fst : ((m : M) × I m) → M) n = Fintype.card (I n) := by
  classical
  have hcard := Fintype.card_congr (nativeSpeciesCoordinate I n)
  have hfilter : Fintype.card {i : ((m : M) × I m) // i.1 = n} =
      sourceSpeciesSize (Sigma.fst : ((m : M) × I m) → M) n := by
    simp [sourceSpeciesSize, Fintype.card_subtype]
  rw [hfilter] at hcard
  exact hcard.symm

omit [∀ m, DecidableEq (I m)] in
theorem nativeSpeciesProportion (n : M) :
    sourceSpeciesProportion (Sigma.fst : ((m : M) × I m) → M) n =
      (Fintype.card (I n) : ℝ) / (∑ m, (Fintype.card (I m) : ℝ)) := by
  rw [sourceSpeciesProportion, nativeSpeciesSize, Fintype.card_sigma, Nat.cast_sum]

end NativeGaussianEmbedding
end AmpLean
