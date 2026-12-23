import AmpLean.NativeCanonicalSourcePopulation
import AmpLean.NativeMicroSourceReaction
import AmpLean.NativePopulationStateMoments

/-! The canonical source's expected denoiser Jacobian is the actual
native Gaussian-field Jacobian integral. It follows from the joint-law
identification and literal preceding-block readout, including singular K. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3200000

noncomputable def nativePopulationFieldJacobianMoment
    {M : Type*} {P : M → Type*} [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    (η : (m : M) → Measure ((P m ⊕ P m) → ℝ))
    (f : (m : M) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    {H : ℕ} (z : NativePopulationStage P H) (t : Fin H) (n : M) :
    EuclideanSpace ℝ (P n × P n) :=
  matrixEuclidean (fun a b => ∫ x,
    nativeFieldJacobian (f n t) (nativePopulationField (fun t => z.mean t n) H t x)
      (z.covarianceInput t n) (a,b) ∂euclideanGaussianRowLaw (η n) (z.factor n))

section Canonical
variable {p : ℕ} {P : Fin p → Type*}
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : Fin p) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : Fin p) → P m) → ℝ) (α : Fin p → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : Fin p) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : Fin p) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (g : ℝ) (lam : Fin p → ℝ) (hlam : ∀ m, 0 ≤ lam m)
    (hscale : α = nativeSparseReactionScale g lam)

include hlam hscale

theorem nativeCanonicalSourceMicroJacobian (u : ℕ) (hu : u < H*L) (hp : 0 < u/L) (n : Fin p) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    nativeMicroJacobianMoment ord hL C z.mean z.covarianceInput f u η
      (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam
        (nativeSourceQueries ord hL C z.mean z.covarianceInput f H) u) hp n =
      nativePopulationFieldJacobianMoment η f z
        ⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩ n := by
  dsimp only
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  let t : Fin H := ⟨u/L-1,by have h := nativeMacro_lt_horizon hL H u hu; omega⟩
  let A := nativePrimitiveSourceFactor ord hL H α
    (nativeConstructedPrimitiveGram C α hα η f hη H hf) n
  let F := nativeSerializedField C n (z.mean (u/L-1) n) (nativePriorBlockIndex ord hL u hp)
  let R := nativeSourceResidualReadout ord C n H
  ext ab
  change (∫ x, nativeFieldJacobian (f n t) (F x) (z.covarianceInput t n) ab
    ∂euclideanGaussianRowLaw (η n)
      (sourcePopulationFactor η (nativeDistinctModeInteraction g) lam
        (nativeSourceQueries ord hL C z.mean z.covarianceInput f H) u n)) = _
  have hj : Measurable (fun x => nativeFieldJacobian (f n t) (F x) (z.covarianceInput t n) ab) :=
    (EuclideanSpace.proj ab).continuous.measurable.comp
      ((hf n t t.isLt).continuous_jacobian.comp (F.continuous.prodMk continuous_const)).measurable
  have hr : Measurable (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu.le) :=
    measurable_euclideanHistoryRestrict (sourceStackPrefixIndex u (H*L) hu.le)
  rw [nativeCanonicalSourcePopulation_prefix_law ord hL C α hα η f hη H hf g lam hlam hscale u hu.le n,
    ← nativeConstructedSourcePrefixFactor_law ord hL C α hα η f hη H hf u hu.le n,
    integral_map hr.aemeasurable hj.aestronglyMeasurable]
  have heq : (fun x => nativeFieldJacobian (f n t)
      (F (sourceChronologicalRestrict (P n ⊕ P n) u (H*L) hu.le x)) (z.covarianceInput t n) ab) =
    fun x => nativeFieldJacobian (f n t)
      (nativePopulationField (fun r => z.mean r n) H t (R x)) (z.covarianceInput t n) ab := by
    funext x
    dsimp only [F]
    rw [nativeSerializedField_full_readout ord hL C z.mean H u hu hp]
  rw [heq]
  have hnative : Measurable (fun x => nativeFieldJacobian (f n t)
      (nativePopulationField (fun r => z.mean r n) H t x) (z.covarianceInput t n) ab) :=
    (EuclideanSpace.proj ab).continuous.measurable.comp
      ((hf n t t.isLt).continuous_jacobian.comp
        ((nativePopulationField (fun r => z.mean r n) H t).continuous.prodMk continuous_const)).measurable
  rw [← integral_map R.continuous.measurable.aemeasurable hnative.aestronglyMeasurable,
    nativeConstructedPrimitiveFactor_native_law ord hL C α hα η f hη H hf n]
  rfl

end Canonical

section State
variable {M : Type*} {P : M → Type*} [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    (η : (m : M) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : M) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    {H : ℕ} (z : NativePopulationStage P H)
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m))
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))

omit [∀ m, DecidableEq (P m)] in
theorem nativePopulationStateProjection_previousField (n : M) (t : ℕ) (ht : t ≤ H) (hp : 0 < t)
    (x : EuclideanSpace ℝ (NativePopulationIndex (P n) H)) :
    nativeStateBlock 3 (nativeTrajectoryStateProjection H t
      (nativePopulationTrajectory (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) H x)) =
      nativePopulationField (fun u => z.mean u n) H ⟨t-1,by omega⟩ x := by
  ext a
  rw [nativeStateBlock_apply,nativeTrajectoryStateProjection_apply H t ht]
  simp only [show (3 : Fin 4) ≠ 0 by decide,show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide,if_false,dif_neg (Nat.ne_of_gt hp),
    nativePopulationTrajectory_field]

theorem nativePopulationStateJacobian_integral (n : M) (t : ℕ) (ht : t ≤ H) (hp : 0 < t) :
    nativeStatePopulationJacobian f z.covarianceInput t n (nativePopulationStateLaws η f z hη hf t n) =
      nativePopulationFieldJacobianMoment η f z ⟨t-1,by omega⟩ n := by
  rw [nativeStatePopulationJacobian,if_neg (Nat.ne_of_gt hp)]
  have hk : nativeOracleSavedCovariance z.covarianceInput t n = z.covarianceInput (t-1) n := by
    cases t with
    | zero => omega
    | succ t => rfl
  rw [hk]
  let F := nativePopulationTrajectory (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) H
  let R := nativeTrajectoryStateProjection (P := P n) H t
  let s : Fin H := ⟨t-1,by omega⟩
  obtain ⟨L,hL⟩ := nativePopulationTrajectory_lipschitz (f n)
    (fun u => z.mean u n) (fun u => z.covarianceInput u n) H (hf n)
  ext ab
  change (∫ y, nativeFieldJacobian (f n (t-1)) (nativeStateBlock 3 y) (z.covarianceInput (t-1) n) ab
    ∂((nativePopulationTrajectoryLaw η f z hη hf n).measure.map R)) = _
  obtain ⟨B,hB⟩ := nativeStateJacobian_test_lipschitz (f n (t-1)) (hf n (t-1) s.isLt)
    (z.covarianceInput (t-1) n) ab
  rw [integral_map R.continuous.measurable.aemeasurable hB.continuous.measurable.aestronglyMeasurable,
    nativePopulationTrajectoryLaw_measure]
  have hm : (∫ y, nativeFieldJacobian (f n (t-1)) (nativeStateBlock 3 (R y))
      (z.covarianceInput (t-1) n) ab ∂(euclideanGaussianRowLaw (η n) (z.factor n)).map F) =
    ∫ x, nativeFieldJacobian (f n (t-1)) (nativeStateBlock 3 (R (F x)))
      (z.covarianceInput (t-1) n) ab ∂euclideanGaussianRowLaw (η n) (z.factor n) :=
    integral_map hL.continuous.measurable.aemeasurable
      (hB.continuous.measurable.comp R.continuous.measurable).aestronglyMeasurable
  rw [hm]
  dsimp only [F]
  dsimp only [R]
  simp_rw [nativePopulationStateProjection_previousField f z n t ht hp]
  rfl

end State
end AmpLean
