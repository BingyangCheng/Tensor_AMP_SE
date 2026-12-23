import AmpLean.NativeMicroQueryExpectations
import AmpLean.NativeSparsePopulationReaction

/-! The serialized source reaction uses expected derivatives that vanish
outside the relevant macro block. `NativeCanonicalSourceQueryMoments` identifies
Gaussian query overlaps with native iterate moments. `NativeCanonicalSourceReaction`
combines the two identities to recover the native reaction. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2600000

section MicroReaction
variable {p : ℕ} {D : Type*} {P : Fin p → Type*}
    [Fintype D] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)] {L : ℕ}
    (ord : ((n : Fin p) → P n) ≃ Fin L) (hL : 0 < L)
    (C : ((n : Fin p) → P n) → ℝ)
    (Θ : ℕ → (n : Fin p) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : Fin p) → NativeCovariance (P n))
    (f : (n : Fin p) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H u : ℕ)
    (η : (n : Fin p) → Measure ((P n ⊕ P n) → ℝ))
    (A : (n : Fin p) → Matrix (GaussianStackIndex Unit u) D ℝ)
    (g : ℝ) (lam : Fin p → ℝ)

noncomputable def nativeMicroJacobianMoment (hp : 0 < u/L) :
    (n : Fin p) → EuclideanSpace ℝ (P n × P n) :=
  fun n => nativeSerializedJacobianMoment C n (Θ (u/L-1) n) (K (u/L-1) n)
    (f n (u/L-1)) (nativePriorBlockIndex ord hL u hp)
    (euclideanGaussianRowLaw (η n) (A n))

theorem nativeMicroSourceReaction_previous
    (hu : u < H*L) (hp : 0 < u/L) (n : Fin p) (q : (m : Fin p) → P m)
    (Q : (m : Fin p) → EuclideanSpace ℝ (P m × P m))
    (hQ : ∀ m, sourceGaussianQueryOverlap η A lam
      (nativeSourceQueries ord hL C Θ K f H u) none
        (some (nativePriorBlockIndex ord hL u hp q)) m =
      lam m * Q m (q m,nativeMicroChannel ord hL u m)) :
    sourceGaussianPopulationReaction η A (nativeDistinctModeInteraction g) lam
        (nativeSourceQueries ord hL C Θ K f H u)
        (nativeSourceQueryDerivatives ord hL C Θ K f H u) none
        (nativePriorBlockIndex ord hL u hp q) n =
      nativePrimitiveReaction C (nativeSparseReactionScale g lam) Q
        (nativeMicroJacobianMoment ord hL C Θ K f u η A hp) n
        (nativeMicroChannel ord hL u) q := by
  apply nativeSparseSourceReaction_entry C g lam Q
    (nativeMicroJacobianMoment ord hL C Θ K f u η A hp) _ _
    (nativeMicroChannel ord hL u) q _ n hQ
  intro m
  exact nativeSourceQueryDerivative_previous ord hL C Θ K f H u η A hu hp m q

theorem nativeMicroSourceReaction_other_blocks
    (hu : u < H*L) (hp : 0 < u/L) (n : Fin p)
    (r : GaussianStackIndex Unit u) (hr : sourceStackClock u r/L ≠ u/L-1) :
    sourceGaussianPopulationReaction η A (nativeDistinctModeInteraction g) lam
      (nativeSourceQueries ord hL C Θ K f H u)
      (nativeSourceQueryDerivatives ord hL C Θ K f H u) none r n = 0 := by
  unfold sourceGaussianPopulationReaction sourcePopulationReaction
  apply Finset.sum_eq_zero
  intro m _
  rw [nativeSourceQueryDerivative_other_blocks ord hL C Θ K f H u η A hu hp m r hr,mul_zero]

theorem nativeMicroSourceReaction_initial (hzero : u/L = 0) (n : Fin p)
    (r : GaussianStackIndex Unit u) :
    sourceGaussianPopulationReaction η A (nativeDistinctModeInteraction g) lam
      (nativeSourceQueries ord hL C Θ K f H u)
      (nativeSourceQueryDerivatives ord hL C Θ K f H u) none r n = 0 := by
  unfold sourceGaussianPopulationReaction sourcePopulationReaction
  apply Finset.sum_eq_zero
  intro m _
  rw [nativeSourceQueryDerivative_initial ord hL C Θ K f H u η A hzero m r,mul_zero]

theorem nativeMicroSourceReaction_after_horizon (hu : H*L ≤ u) (n : Fin p)
    (r : GaussianStackIndex Unit u) :
    sourceGaussianPopulationReaction η A (nativeDistinctModeInteraction g) lam
      (nativeSourceQueries ord hL C Θ K f H u)
      (nativeSourceQueryDerivatives ord hL C Θ K f H u) none r n = 0 := by
  unfold sourceGaussianPopulationReaction sourcePopulationReaction
  apply Finset.sum_eq_zero
  intro m _
  rw [nativeSourceQueryDerivative_after_horizon ord hL C Θ K f H u η A hu m r,mul_zero]

end MicroReaction
end AmpLean
