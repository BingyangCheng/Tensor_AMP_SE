import AmpLean.NativePopulationStateMoments

/-! The previous/current iterate moment in the state-law transfer is the
actual mixed-time Gaussian iterate Gram, with the previous channel first. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2200000

theorem nativePopulationStateProjection_previous {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P)
    (H t : ℕ) (ht : t ≤ H) (hp : 0 < t)
    (x : EuclideanSpace ℝ (NativePopulationIndex P H)) (a : P) :
    nativeTrajectoryStateProjection H t (nativePopulationTrajectory f Θ K H x) (1,a) =
      nativePopulationIterate f Θ K H ⟨t-1,by omega⟩ x a := by
  rw [nativeTrajectoryStateProjection_apply H t ht]
  simp only [show (1 : Fin 4) ≠ 0 by decide,if_false,if_true,if_neg (Nat.ne_of_gt hp),
    nativePopulationTrajectory_iterate]

theorem nativePopulationStateMoment_previous_current
    {M : Type*} {P : M → Type*} [∀ m, Fintype (P m)]
    (η : (m : M) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : M) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    {H : ℕ} (z : NativePopulationStage P H)
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m))
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))
    (n : M) (t : ℕ) (ht : t ≤ H) (hp : 0 < t) :
    nativeStateMoment (nativePopulationStateLaws η f z hη hf t n) 1 2 =
      matrixEuclidean (fun a b => nativePopulationIterateGram η f z n
        (⟨t-1,by omega⟩,a) (⟨t,by omega⟩,b)) := by
  ext ab
  rw [nativePopulationStateMoment_integral]
  simp_rw [nativePopulationStateProjection_previous _ _ _ H t ht hp,
    nativePopulationStateProjection_current _ _ _ H t ht]
  rfl

end AmpLean
