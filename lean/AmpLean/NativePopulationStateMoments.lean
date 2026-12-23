import AmpLean.NativePopulationTrajectory

/-! The state projections used by empirical coefficient transfer have the
same planted/current-iterate moments as the constructed Gaussian readouts.
Both moment identities are identities of actual pushforward integrals. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2000000
attribute [local irreducible] nativePopulationIterate nativePopulationTrajectory
  nativePopulationStageUpTo nativePopulationStep nativeModeCovarianceMap

theorem nativePopulationStateProjection_planted {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T t : ℕ) (ht : t ≤ T)
    (x : EuclideanSpace ℝ (NativePopulationIndex P T)) (p : P) :
    nativeTrajectoryStateProjection T t (nativePopulationTrajectory f Θ K T x) (0,p) =
      x (Sum.inl (Sum.inl p)) := by
  rw [nativeTrajectoryStateProjection_apply T t ht]
  simp only [if_true,nativePopulationTrajectory_planted]

theorem nativePopulationStateProjection_current {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T t : ℕ) (ht : t ≤ T)
    (x : EuclideanSpace ℝ (NativePopulationIndex P T)) (p : P) :
    nativeTrajectoryStateProjection T t (nativePopulationTrajectory f Θ K T x) (2,p) =
      nativePopulationIterate f Θ K T ⟨t,by omega⟩ x p := by
  rw [nativeTrajectoryStateProjection_apply T t ht]
  simp only [show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 1 by decide,
    if_false,if_true,nativePopulationTrajectory_iterate]

section StateLaw
variable {S : Type*} {P : S → Type*} [∀ n, Fintype (P n)]
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ)) [∀ n, IsProbabilityMeasure (η n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    {T : ℕ} (z : NativePopulationStage P T)
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n))
    (hf : ∀ n s, s < T → NativeRowMapRegular (f n s))

noncomputable def nativePopulationStateLaws (t : ℕ) (n : S) :
    Measure (EuclideanSpace ℝ (Fin 4 × P n)) :=
  (nativeTrajectoryStateLaw (nativePopulationTrajectoryLaw η f z hη hf n) t).measure

theorem nativePopulationStateMoment_integral (n : S) (t : ℕ) (r s : Fin 4) (p q : P n) :
    nativeStateMoment (nativePopulationStateLaws η f z hη hf t n) r s (p,q) =
      ∫ x,
        nativeTrajectoryStateProjection T t
          (nativePopulationTrajectory (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) T x) (r,p) *
        nativeTrajectoryStateProjection T t
          (nativePopulationTrajectory (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) T x) (s,q)
            ∂euclideanGaussianRowLaw (η n) (z.factor n) := by
  let g := nativePopulationTrajectory (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) T
  let A := nativeTrajectoryStateProjection (P := P n) T t
  obtain ⟨L,hL⟩ := nativePopulationTrajectory_lipschitz (f n) _ _ T (hf n)
  change (∫ y, y (r,p)*y (s,q) ∂((nativePopulationTrajectoryLaw η f z hη hf n).measure.map A)) = _
  rw [integral_map A.continuous.measurable.aemeasurable
    (pseudoLipschitzTwo_coordinate_product (r,p) (s,q)).continuous.measurable.aestronglyMeasurable,
    nativePopulationTrajectoryLaw_measure]
  exact integral_map hL.continuous.measurable.aemeasurable
    (((pseudoLipschitzTwo_coordinate_product (r,p) (s,q)).continuous.measurable.comp A.continuous.measurable).aestronglyMeasurable)

theorem nativePopulationStateMoment_signal (n : S) (t : ℕ) (ht : t ≤ T) :
    nativeStateMoment (nativePopulationStateLaws η f z hη hf t n) 0 2 =
      nativePopulationSignalMomentAt η f z ⟨t,by omega⟩ n := by
  ext pq
  rw [nativePopulationStateMoment_integral]
  simp_rw [nativePopulationStateProjection_planted _ _ _ T t ht,
    nativePopulationStateProjection_current _ _ _ T t ht]
  rfl

theorem nativePopulationStateMoment_iterate (n : S) (t : ℕ) (ht : t ≤ T) :
    nativeStateMoment (nativePopulationStateLaws η f z hη hf t n) 2 2 =
      matrixEuclidean (fun p q => nativePopulationIterateGram η f z n
        (⟨t,by omega⟩,p) (⟨t,by omega⟩,q)) := by
  ext pq
  rw [nativePopulationStateMoment_integral]
  simp_rw [nativePopulationStateProjection_current _ _ _ T t ht]
  rfl

end StateLaw
end AmpLean
