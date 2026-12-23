import AmpLean.NativeSourceQueryReadout
import AmpLean.NativePrimitiveSourceFactor
import AmpLean.SourceReactionPrefix

/-! The Gaussian overlaps of the lifted queries equal the native iterate Grams
by the joint-law pushforward. `NativeSourcePopulationCovariance` uses these
moments to prove the source covariance recursion. `NativeCanonicalSourcePopulation`
then identifies the constructed and canonical population laws. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2800000

section Identification
variable {M : Type} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : M) → P m) → ℝ) (α : M → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : M) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : M) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))

noncomputable def nativeConstructedSourcePrefixFactor (u : ℕ) (hu : u ≤ H*L) (n : M) :
    Matrix (GaussianStackIndex Unit u) (Fin H × ((m : M) → P m)) ℝ :=
  (nativePrimitiveSourceFactor ord hL H α
    (nativeConstructedPrimitiveGram C α hα η f hη H hf) n).submatrix
      (sourceStackPrefixIndex u (H*L) hu) id

theorem nativeConstructedSourcePrefixFactor_law (u : ℕ) (hu : u ≤ H*L) (n : M) :
    (euclideanGaussianRowLaw (η n) (nativePrimitiveSourceFactor ord hL H α
        (nativeConstructedPrimitiveGram C α hα η f hη H hf) n)).map
      (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu) =
        euclideanGaussianRowLaw (η n)
          (nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu n) :=
  euclideanGaussianRowLaw_restrict (η n) _ (sourceStackPrefixIndex u (H*L) hu)

theorem nativeConstructedSourceQueryOverlap
    (lam : M → ℝ) (u : ℕ) (hu : u ≤ H*L) (n : M)
    (l k : Option (GaussianStackIndex Unit u))
    (hl : sourceQueryClock u l < H*L) (hk : sourceQueryClock u k < H*L) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    sourceGaussianQueryOverlap η
      (nativeConstructedSourcePrefixFactor ord hL C α hα η f hη H hf u hu) lam
      (nativeSourceQueries ord hL C z.mean z.covarianceInput f H u) l k n =
      lam n * nativePopulationIterateGram η f z n
        (nativeSourceQueryMacro hL H u l hl,nativeMicroChannel ord hL (sourceQueryClock u l) n)
        (nativeSourceQueryMacro hL H u k hk,nativeMicroChannel ord hL (sourceQueryClock u k) n) := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let A := nativePrimitiveSourceFactor ord hL H α
    (nativeConstructedPrimitiveGram C α hα η f hη H hf) n
  let q := nativeSourceQueries ord hL C z.mean z.covarianceInput f H u n
  let R := nativeSourceResidualReadout ord C n H
  let gl := fun y => nativePopulationIterate (f n) (fun t => z.mean t n)
    (fun t => z.covarianceInput t n) H (nativeSourceQueryMacro hL H u l hl) y
      (nativeMicroChannel ord hL (sourceQueryClock u l) n)
  let gk := fun y => nativePopulationIterate (f n) (fun t => z.mean t n)
    (fun t => z.covarianceInput t n) H (nativeSourceQueryMacro hL H u k hk) y
      (nativeMicroChannel ord hL (sourceQueryClock u k) n)
  have hq : Measurable (fun x => q l x*q k x) :=
    (nativeSourceQueries_measurable ord hL C z.mean z.covarianceInput f H hf u n l).mul
      (nativeSourceQueries_measurable ord hL C z.mean z.covarianceInput f H hf u n k)
  have hr : Measurable (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu) :=
    measurable_euclideanHistoryRestrict (sourceStackPrefixIndex u (H*L) hu)
  obtain ⟨Ll,hgl⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ H (hf n)
    (nativeSourceQueryMacro hL H u l hl) (nativeMicroChannel ord hL (sourceQueryClock u l) n)
  obtain ⟨Lk,hgk⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ H (hf n)
    (nativeSourceQueryMacro hL H u k hk) (nativeMicroChannel ord hL (sourceQueryClock u k) n)
  have hg : Measurable (fun y => gl y*gk y) := hgl.continuous.measurable.mul hgk.continuous.measurable
  unfold sourceGaussianQueryOverlap
  rw [← nativeConstructedSourcePrefixFactor_law ord hL C α hα η f hη H hf u hu n,
    integral_map hr.aemeasurable hq.aestronglyMeasurable]
  change lam n * (∫ x,
    q l (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu x) *
      q k (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu x)
        ∂euclideanGaussianRowLaw (η n) A) = _
  have heq : (fun x =>
      q l (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu x) *
        q k (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu x)) =
      fun x => gl (R x)*gk (R x) := by
    funext x
    dsimp only [q]
    rw [nativeSourceQueries_full_readout ord hL C z.mean z.covarianceInput f H u hu n l hl,
      nativeSourceQueries_full_readout ord hL C z.mean z.covarianceInput f H u hu n k hk]
  rw [heq]
  rw [← integral_map R.continuous.measurable.aemeasurable hg.aestronglyMeasurable,
    nativeConstructedPrimitiveFactor_native_law ord hL C α hα η f hη H hf n]
  rfl

end Identification
end AmpLean
