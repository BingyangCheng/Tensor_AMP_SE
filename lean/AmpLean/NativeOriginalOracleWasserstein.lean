import AmpLean.NativeSourceOracleWasserstein
import AmpLean.NativeOriginalPopulation
import AmpLean.NestedProbabilityApproximation

/-! The source noise extension is removed after exact path identification.
The complete oracle W2 row law is obtained on the original probability
space from the original planted--initial laws and rectangular noise. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 4600000

theorem nativePopulationStaticSecondMomentLaw_recover {P : Type*} [Fintype P]
    (η : SecondMomentLaw (EuclideanSpace ℝ (P ⊕ P))) :
    euclideanStaticSecondMomentLaw (nativePopulationStaticLaw η)
      (nativePopulationStaticLaw_integrable η) = η :=
  secondMomentLaw_eq_of_measure_eq _ _ (nativePopulationStaticLaw_recover η)

section Original
variable {p : ℕ} {I : ℕ → Fin p → Type} {P : Fin p → Type}
    [∀ k m, Fintype (I k m)] [∀ k m, DecidableEq (I k m)] [∀ k m, Nonempty (I k m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → SecondMomentLaw (EuclideanSpace ℝ (P m ⊕ P m)))
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (H : ℕ) (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hpos : ∀ m, 0 < lam m)
    (hscale : α = nativeSparseReactionScale g lam)
    (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k)
    {Sample : ℕ → Type} [∀ k, MeasurableSpace (Sample k)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (e : (k : ℕ) → Sample k → NativeArrays (I k) P × NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → ((m : Fin p) → I k m) → ℝ)
    (he : ∀ k, Measurable (e k)) (hG : ∀ k, Measurable (G k))
    (hnoise : ∀ k, (μ k).map (G k) = standardGaussianVector ((m : Fin p) → I k m))
    (hind : ∀ k, IndepFun (e k) (G k) (μ k))
    (hprop : ∀ n, Tendsto (fun k => sourceSpeciesProportion (Sigma.fst : ((m : Fin p) × I k m) → Fin p) n)
      atTop (𝓝 (lam n)))
    (hp : 3 ≤ p) (hg : 0 ≤ g)
    (hdim : Tendsto (fun k => (Fintype.card ((m : Fin p) × I k m) : ℝ)) atTop atTop)
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (fun i : I k n => nativeRow
        (nativeJoinedInitialization ((e k ω).1 n) ((e k ω).2 n)) i)) (η n)) 0)

include ord hL he hG hnoise hind hpos hprop hp hg hdim hinit hscale hν

theorem nativeOriginalScaledOracle_wasserstein (n : Fin p) :
    let z := nativeOriginalPopulationStage C α hα η f H hf;
    ProbabilityLimit μ (fun k ω => wassersteinTwo
      (empiricalSecondMomentLaw (nativeTrajectoryRow (e k ω).1
        (nativeOraclePath f z.mean (nativeOriginalPopulationReaction C α hα η f H hf) z.covarianceInput
          (e k ω).1 (e k ω).2
          (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I k m)) (ν k))
            (nativeModeGaussianField C (ν k) (G k ω)))) n H))
      (nativeOriginalPopulationTrajectoryLaw C α hα η f H hf n)) 0 := by
  classical
  let μe := fun k => (μ k).prod (standardGaussianVector (Fin p → ((m : Fin p) × I k m)))
  let ee := fun k (z : Sample k × ((Fin p → ((m : Fin p) × I k m)) → ℝ)) => e k z.1
  let Ge := fun k => nativeEmbeddedNoise (I k) (G k)
  have hee (k : ℕ) : Measurable (ee k) := (he k).comp measurable_fst
  have hGe (k : ℕ) : Measurable (Ge k) :=
    measurable_gaussianExtendedNoise (nativePermutationProjection (I k)) (G k) (hG k)
  have hNe (k : ℕ) : (μe k).map (Ge k) = standardGaussianVector (Fin p → ((m : Fin p) × I k m)) :=
    nativeEmbeddedNoise_law (I k) (μ k) (G k) (hG k) (hnoise k)
  have hie (k : ℕ) : IndepFun (ee k) (Ge k) (μe k) :=
    nativeEmbeddedNoise_covariate_independent (I k) (μ k) (e k) (G k)
      (he k) (hG k) (hnoise k) (hind k)
  have hi (m : Fin p) : ProbabilityLimit μe (fun k ω => empiricalWassersteinTwo
      (fun i : I k m => euclideanStaticCoordinates (P m ⊕ P m)
        (Sum.elim ((ee k ω).1 m i) ((ee k ω).2 m i)))
      (euclideanStaticSecondMomentLaw (nativePopulationStaticLaw (η m))
        (nativePopulationStaticLaw_integrable (η m)))) 0 := by
    rw [nativePopulationStaticSecondMomentLaw_recover]
    simp only [empiricalWassersteinTwo_nonempty]
    exact probabilityLimit_product_fst μ
      (fun k => standardGaussianVector (Fin p → ((m : Fin p) × I k m))) _ _ (hinit m)
  have h := nativeSourceScaledOracle_wasserstein ord hL C α hα
    (fun m => nativePopulationStaticLaw (η m)) f
    (fun m => nativePopulationStaticLaw_integrable (η m)) H hf
    g lam hpos hscale ν hν μe ee Ge hee hGe hNe hie hprop hp hg hdim hi n
  dsimp only at h ⊢
  simp only [empiricalWassersteinTwo_nonempty,Ge,nativeEmbeddedNoise_recover,ee] at h
  change ProbabilityLimit μe (fun k ω => wassersteinTwo
    (empiricalSecondMomentLaw (nativeTrajectoryRow (e k ω.1).1
      (nativeOraclePath f (nativeOriginalPopulationStage C α hα η f H hf).mean
        (nativeOriginalPopulationReaction C α hα η f H hf)
        (nativeOriginalPopulationStage C α hα η f H hf).covarianceInput
        (e k ω.1).1 (e k ω.1).2
        (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I k m)) (ν k))
          (nativeModeGaussianField C (ν k) (G k ω.1)))) n H))
    (nativeOriginalPopulationTrajectoryLaw C α hα η f H hf n)) 0 at h
  exact (probabilityLimit_product_fst_iff μ
    (fun k => standardGaussianVector (Fin p → ((m : Fin p) × I k m))) _ _).mp h

end Original
end AmpLean
