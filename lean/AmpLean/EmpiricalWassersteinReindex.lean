import AmpLean.NativeSourceTrajectoryWasserstein
import AmpLean.ProbabilityFinitePrefix

/-! Literal empirical laws are invariant under finite row equivalences,
including empty finite systems under the established W2 convention. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 1600000

theorem empiricalRowMeasure_reindex {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (e : I ≃ J) (X : J → E) :
    empiricalRowMeasure (X ∘ e) = empiricalRowMeasure X := by
  unfold empiricalRowMeasure
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun i => Measure.dirac (X i))

theorem empiricalSecondMomentLaw_reindex {I J E : Type*}
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (e : I ≃ J) (X : J → E) :
    empiricalSecondMomentLaw (X ∘ e) = empiricalSecondMomentLaw X :=
  secondMomentLaw_eq_of_measure_eq _ _ (empiricalRowMeasure_reindex e X)

theorem empiricalWassersteinTwo_reindex {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (e : I ≃ J) (X : J → E) (ρ : SecondMomentLaw E) :
    empiricalWassersteinTwo (X ∘ e) ρ = empiricalWassersteinTwo X ρ := by
  classical
  by_cases hi : Nonempty I
  · letI := hi
    letI : Nonempty J := ⟨e (Classical.choice hi)⟩
    rw [empiricalWassersteinTwo_nonempty,empiricalWassersteinTwo_nonempty,
      empiricalSecondMomentLaw_reindex]
  · have hj : ¬ Nonempty J := fun h => hi ⟨e.symm (Classical.choice h)⟩
    simp only [empiricalWassersteinTwo,dif_neg hi,dif_neg hj]

end AmpLean
