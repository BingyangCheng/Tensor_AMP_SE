import AmpLean.NativeCanonicalSourcePath
import AmpLean.EmpiricalWassersteinReindex

/-! The concrete source trajectory theorem now supplies the native scaled
oracle's complete empirical row law. Finite path and row-index identities
are proved internally, rather than supplied as matching premises. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 4200000

theorem measurable_nativeSourceStaticRows {p : ℕ} {I P : Fin p → Type}
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    (n : Fin p) (i : (m : Fin p) × I m) :
    Measurable (fun z : NativeArrays I P × NativeArrays I P => nativeSourceStaticRows n z i) := by
  unfold nativeSourceStaticRows
  split_ifs with h
  · apply measurable_pi_lambda
    intro c
    cases c <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  · exact measurable_const

section Oracle
variable {p : ℕ} {I : ℕ → Fin p → Type} {P : Fin p → Type}
    [∀ k m, Fintype (I k m)] [∀ k m, DecidableEq (I k m)] [∀ k m, Nonempty (I k m)]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hpos : ∀ m, 0 < lam m)
    (hscale : α = nativeSparseReactionScale g lam)
    (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k)
    {Sample : ℕ → Type} [∀ k, MeasurableSpace (Sample k)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsProbabilityMeasure (μ k)]
    (e : (k : ℕ) → Sample k → NativeArrays (I k) P × NativeArrays (I k) P)
    (G : (k : ℕ) → Sample k → (Fin p → ((m : Fin p) × I k m)) → ℝ)
    (he : ∀ k, Measurable (e k)) (hG : ∀ k, Measurable (G k))
    (hnoise : ∀ k, (μ k).map (G k) = standardGaussianVector (Fin p → ((m : Fin p) × I k m)))
    (hind : ∀ k, IndepFun (e k) (G k) (μ k))
    (hprop : ∀ n, Tendsto (fun k => sourceSpeciesProportion (Sigma.fst : ((m : Fin p) × I k m) → Fin p) n)
      atTop (𝓝 (lam n)))
    (hp : 3 ≤ p) (hg : 0 ≤ g)
    (hdim : Tendsto (fun k => (Fintype.card ((m : Fin p) × I k m) : ℝ)) atTop atTop)
    (hinit : ∀ n, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (fun i : I k n => euclideanStaticCoordinates (P n ⊕ P n)
        (Sum.elim ((e k ω).1 n i) ((e k ω).2 n i)))
      (euclideanStaticSecondMomentLaw (η n) (hη n))) 0)

include ord hL he hG hnoise hind hpos hprop hp hg hdim hinit hscale hν

theorem nativeSourceScaledOracle_wasserstein (n : Fin p) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (e k ω).1
        (nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput
          (e k ω).1 (e k ω).2
          (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I k m)) (ν k))
            (nativeModeGaussianField C (ν k) (nativeOrbitGaussian (I k) (G k ω))))) n H)
      (nativePopulationTrajectoryLaw η f z hη hf n)) 0 := by
  classical
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let φ := nativeSourceQueries ord hL C z.mean z.covarianceInput f H
  let dφ := nativeSourceQueryDerivatives ord hL C z.mean z.covarianceInput f H
  let β := sourcePopulationReactionTable η (nativeDistinctModeInteraction g) lam φ dφ
  have hi : ∀ m, ProbabilityLimit μ (fun k ω => empiricalWassersteinTwo
      (fun i : {i : ((m : Fin p) × I k m) // i.1 = m} =>
        euclideanStaticCoordinates (P m ⊕ P m) (nativeSourceStaticRows m (e k ω) i))
      (euclideanStaticSecondMomentLaw (η m) (hη m))) 0 := by
    intro m
    have hr (k : ℕ) (ω : Sample k) :
        empiricalWassersteinTwo
          (fun i : {i : ((m : Fin p) × I k m) // i.1 = m} =>
            euclideanStaticCoordinates (P m ⊕ P m) (nativeSourceStaticRows m (e k ω) i))
          (euclideanStaticSecondMomentLaw (η m) (hη m)) =
        empiricalWassersteinTwo
          (fun i : I k m => euclideanStaticCoordinates (P m ⊕ P m)
            (Sum.elim ((e k ω).1 m i) ((e k ω).2 m i)))
          (euclideanStaticSecondMomentLaw (η m) (hη m)) := by
      rw [← empiricalWassersteinTwo_reindex (nativeSpeciesCoordinate (I k) m)]
      apply congrArg (fun rows => empiricalWassersteinTwo rows _)
      funext i
      rw [Function.comp_apply]
      exact congrArg (euclideanStaticCoordinates (P m ⊕ P m))
        (nativeSourceStaticRows_mode (e k ω).1 (e k ω).2 m i)
    simpa only [hr] using hinit m
  have h := nativeSerializedSourceTrajectory_wasserstein ord hL C α hα η f hη H hf
    g lam hscale μ (fun _ => Sigma.fst) (fun _ => nativeSourceStaticRows)
    (fun _ => measurable_nativeSourceStaticRows) e G he hG hnoise hind hpos hprop hp hg hdim hi n
  have hr (k : ℕ) (ω : Sample k) :
      empiricalWassersteinTwo
        (fun i : {i : ((m : Fin p) × I k m) // i.1 = n} =>
          nativeSourceTrajectoryReadout ord C n H
            (fun t => z.mean t n) (fun t => z.covarianceInput t n) (f n)
            (sourcePathRow nativeSourceStaticRows Sigma.fst φ β
              (fun w => nativeDistinctModeInteraction g (Sigma.fst ∘ w)) (G k ω) (e k ω) (H*L) n i))
        (nativePopulationTrajectoryLaw η f z hη hf n) =
      empiricalWassersteinTwo
        (nativeTrajectoryRow (e k ω).1
          (nativeOraclePath f z.mean (nativePopulationReactionMatrices C α η f z hη hf) z.covarianceInput
            (e k ω).1 (e k ω).2
            (nativeScaledOperator (g/nativeSourceInteractionScale p (Fintype.card ((m : Fin p) × I k m)) (ν k))
              (nativeModeGaussianField C (ν k) (nativeOrbitGaussian (I k) (G k ω))))) n H)
        (nativePopulationTrajectoryLaw η f z hη hf n) := by
    rw [← empiricalWassersteinTwo_reindex (nativeSpeciesCoordinate (I k) n)]
    apply congrArg (fun rows => empiricalWassersteinTwo rows _)
    funext i
    exact nativeCanonicalSourceTrajectoryRow ord hL C α hα η f hη H hf
      g lam (fun m => (hpos m).le) hscale (ν k) (hν k) (G k ω) (e k ω).1 (e k ω).2 n i
  dsimp only [z,φ,dφ,β] at hr
  simpa only [hr] using h

end Oracle
end AmpLean
