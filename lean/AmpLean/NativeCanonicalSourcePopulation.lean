import AmpLean.NativeSourcePopulationCovariance
import AmpLean.SourceRectangularPopulationUniqueness

/-! Identification of the actual canonical source population with the
constructed native population. Its source covariance recursion is proved
from the literal query integrals, and uniqueness supplies the joint laws.
The complete trajectory law includes the final denoised iterate. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3200000

section Canonical
variable {p : ℕ} {P : Fin p → Type*}
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))

noncomputable def nativeConstructedSourcePopulationFactors (u : ℕ) (n : Fin p) :
    Matrix (GaussianStackIndex Unit u) (Fin H × ((m : Fin p) → P m)) ℝ :=
  if hu : u ≤ H*L then nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu n
  else 0

theorem nativeConstructedSourcePopulationFactors_within (u : ℕ) (hu : u ≤ H*L) (n : Fin p) :
    nativeConstructedSourcePopulationFactors ord hL C α hα η f hη H hf u n =
      nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu n := dif_pos hu

theorem nativeConstructedSourcePrefixFactor_full (n : Fin p) :
    nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf (H*L) le_rfl n =
      nativePrimitiveSourceFactor ord hL H α (nativeConstructedPrimitiveGram C α hα η f hη H hf) n := by
  ext r d
  change nativePrimitiveSourceFactor ord hL H α _ n (sourceStackPrefixIndex (H*L) (H*L) le_rfl r) d = _
  rw [sourceStackPrefixIndex_refl]

variable (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ n, 0 ≤ lam n)
    (hscale : α = nativeSparseReactionScale g lam)
include hlam hscale

theorem nativeCanonicalSourcePopulation_prefix_law (u : ℕ) (hu : u ≤ H*L) (n : Fin p) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    euclideanGaussianRowLaw (η n)
      (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam
        (nativeSourceQueries ord hL C z.mean z.covarianceInput f H) u n) =
      euclideanGaussianRowLaw (η n)
        (nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu n) := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let B := nativeConstructedSourcePopulationFactors ord hL C α hα η f hη H hf
  choose A hA using nativeSourceQueries_lipschitz ord hL C z.mean z.covarianceInput f H hf
  have hB : ∀ t < H*L, ∀ n l k, (B (t+1) n*(B (t+1) n).transpose)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
      (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
        sourceFullMomentKernel (nativeDistinctModeInteraction g)
          (sourceGaussianQueryOverlap η (B t) lam (φ t)) n l k := by
    intro t ht n l k
    simp only [B,nativeConstructedSourcePopulationFactors_within ord hL C α hα η f hη H hf
      (t+1) (Nat.succ_le_of_lt ht)]
    have he : nativeConstructedSourcePopulationFactors ord hL C α hα η f hη H hf t =
        nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf t ht.le := by
      funext m
      exact nativeConstructedSourcePopulationFactors_within ord hL C α hα η f hη H hf t ht.le m
    rw [he]
    exact nativeConstructedSourcePrefixFactor_covariance_recursion ord hL C α hα η f hη H hf
      g lam hscale t ht n l k
  have h := sourcePopulationFactor_law_eq_rectangular η hη (nativeDistinctModeInteraction g)
    lam hlam φ (H*L) A (fun t _ n l => hA t n l) B hB u hu n
  dsimp only [B] at h
  rw [nativeConstructedSourcePopulationFactors_within ord hL C α hα η f hη H hf u hu] at h
  exact h

theorem nativeCanonicalSourcePopulation_residual_law (n : Fin p) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    (euclideanGaussianRowLaw (η n)
      (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam
        (nativeSourceQueries ord hL C z.mean z.covarianceInput f H) (H*L) n)).map
      (nativeSourceResidualReadout ord C n H) = euclideanGaussianRowLaw (η n) (z.factor n) := by
  dsimp only
  rw [nativeCanonicalSourcePopulation_prefix_law ord hL C α hα η f hη H hf g lam hlam hscale
    (H*L) le_rfl n,nativeConstructedSourcePrefixFactor_full]
  exact nativeConstructedPrimitiveFactor_native_law ord hL C α hα η f hη H hf n

theorem nativeCanonicalSourcePopulation_trajectory_law (n : Fin p) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    (euclideanGaussianRowLaw (η n)
      (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam
        (nativeSourceQueries ord hL C z.mean z.covarianceInput f H) (H*L) n)).map
      (nativeSourceTrajectoryReadout ord C n H (fun t => z.mean t n)
        (fun t => z.covarianceInput t n) (f n)) =
      (nativePopulationTrajectoryLaw η f z hη hf n).measure := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let ρ := euclideanGaussianRowLaw (η n)
    (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam φ (H*L) n)
  let R := nativeSourceResidualReadout ord C n H
  let F := nativePopulationTrajectory (f n) (fun t => z.mean t n) (fun t => z.covarianceInput t n) H
  obtain ⟨A,hA⟩ := nativePopulationTrajectory_lipschitz (f n) _ _ H (hf n)
  change ρ.map (F ∘ R) = _
  rw [← Measure.map_map hA.continuous.measurable R.continuous.measurable]
  rw [nativeCanonicalSourcePopulation_residual_law ord hL C α hα η f hη H hf g lam hlam hscale n]
  rfl

end Canonical
end AmpLean
