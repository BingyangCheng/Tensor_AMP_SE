import AmpLean.NativeArrayMeasurability
import AmpLean.NativeTrajectoryRows
import AmpLean.ProbabilityFinitePrefix

/-! Measurability of the actual empirical-covariance AMP is proved by
finite recursion. The Jacobian is evaluated at the preceding saved
field and random covariance, rather than at a population substitute. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3600000

def NativeAMPStateMeasurable {Sample S : Type*} {I P : S → Type*}
    [MeasurableSpace Sample] [∀ n, Fintype (P n)]
    (z : Sample → NativeAMPState I P) : Prop :=
  (∀ n, Measurable (fun ω => (z ω).previous n)) ∧
  (∀ n, Measurable (fun ω => (z ω).current n)) ∧
  (∀ n, Measurable (fun ω => (z ω).previousField n)) ∧
  (∀ n, Measurable (fun ω => (z ω).previousCovariance n))

section Path
variable {Sample S : Type*} {I P : S → Type*}
    [MeasurableSpace Sample] [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (H : ℕ) (hf : ∀ n t, t < H → NativeRowMapRegular (f n t))
    (A X₀ : Sample → NativeArrays I P)
    (G : Sample → ((n : S) → I n) → ℝ) (ν : ℝ)
    (hA : Measurable A) (hX₀ : Measurable X₀) (hG : Measurable G)

include hf hA hX₀ hG

omit C α hα A X₀ G ν hA hX₀ hG in
theorem measurable_nativeAMPJacobian (t : ℕ) (ht : t ≤ H)
    (z : Sample → NativeAMPState I P) (hz : NativeAMPStateMeasurable z) (n : S) :
    Measurable (fun ω => nativeAMPJacobian f t (z ω) n) := by
  unfold nativeAMPJacobian
  by_cases h0 : t = 0
  · simp only [if_pos h0]
    exact measurable_const
  · simp only [if_neg h0]
    exact measurable_nativeAverageJacobian (f n (t-1)) (hf n (t-1) (by omega))
      _ _ (hz.2.2.1 n) (hz.2.2.2 n)

omit hα A X₀ G ν hA hX₀ hG in
theorem measurable_nativeAMPReaction (t : ℕ) (ht : t ≤ H)
    (z : Sample → NativeAMPState I P) (hz : NativeAMPStateMeasurable z) (n : S) :
    Measurable (fun ω => nativeAMPReaction C α f t (z ω) n) := by
  exact measurable_nativeModeReactionMap C α _ _
    (fun m => measurable_nativeOverlap _ _ (hz.1 m) (hz.2.1 m))
    (fun m => measurable_nativeAMPJacobian f H hf t ht z hz m) n

omit hα X₀ hX₀ in
theorem measurable_nativeAMPField (t : ℕ) (ht : t ≤ H)
    (z : Sample → NativeAMPState I P) (hz : NativeAMPStateMeasurable z) (n : S) :
    Measurable (fun ω => nativeAMPField C α f (A ω)
      (nativeModeGaussianField C ν (G ω)) t (z ω) n) := by
  have hAn : Measurable (fun ω => A ω n) := (measurable_pi_apply n).comp hA
  have hm := measurable_nativeModeCovarianceMap C α
    (fun ω m => nativeOverlap (A ω m) ((z ω).current m))
    (fun m => measurable_nativeOverlap _ _ ((measurable_pi_apply m).comp hA) (hz.2.1 m)) n
  have hs := measurable_nativeRightMultiply _ _ hAn hm
  have hn := measurable_nativeModeGaussianField C ν G (fun ω => (z ω).current) hG hz.2.1 n
  have ho := measurable_nativeRightMultiply _ _ (hz.1 n)
    (measurable_nativeAMPReaction C α f H hf t ht z hz n)
  exact (hs.add hn).sub ho

include hA hX₀ hG hf
theorem nativeAMPPath_measurable_components (t : ℕ) (ht : t ≤ H) :
    NativeAMPStateMeasurable (fun ω => nativeAMPPath C α hα f (A ω) (X₀ ω)
      (nativeModeGaussianField C ν (G ω)) t) := by
  induction t with
  | zero =>
      exact ⟨fun _ => measurable_const,fun n => (measurable_pi_apply n).comp hX₀,
        fun _ => measurable_const,fun _ => measurable_const⟩
  | succ t ih =>
      have hprev := ih (by omega)
      let z := fun ω => nativeAMPPath C α hα f (A ω) (X₀ ω)
        (nativeModeGaussianField C ν (G ω)) t
      have hb (n : S) := measurable_nativeAMPField C α f H hf A G ν hA hG t (by omega) z hprev n
      have hK (n : S) := measurable_nativeEmpiricalCovariance C α hα
        (fun ω => (z ω).current) hprev.2.1 n
      refine ⟨hprev.2.1,?_,hb,hK⟩
      intro n
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro a
      exact (EuclideanSpace.proj a).continuous.measurable.comp
        ((hf n t (by omega)).continuous.measurable.comp
          ((measurable_nativeRow _ (hb n) i).prodMk (hK n)))

include hA hX₀ hG hf
theorem measurable_nativeAMPPathTrajectoryRow (n : S) (i : I n) :
    Measurable (fun ω => nativeTrajectoryRow (A ω)
      (nativeAMPPath C α hα f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω))) n H i) := by
  have hz (t : ℕ) (ht : t ≤ H) := nativeAMPPath_measurable_components
    C α hα f H hf A X₀ G ν hA hX₀ hG t ht
  have he : Measurable (fun ω => nativeTrajectoryArray (A ω)
      (nativeAMPPath C α hα f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω))) n H) := by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro r
    rcases r with a | (⟨t,a⟩ | ⟨t,a⟩)
    · exact (measurable_pi_apply a).comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply n).comp hA))
    · exact (measurable_pi_apply a).comp ((measurable_pi_apply j).comp ((hz t (by omega)).2.1 n))
    · exact (measurable_pi_apply a).comp ((measurable_pi_apply j).comp ((hz (t+1) (by omega)).2.2.1 n))
  exact measurable_nativeRow _ he i

include hA hX₀ hG hf
theorem measurable_nativeAMPPathWasserstein (n : S)
    (ρ : SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) H))) :
    Measurable (fun ω => empiricalWassersteinTwo
      (nativeTrajectoryRow (A ω)
        (nativeAMPPath C α hα f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω))) n H) ρ) :=
  measurable_empiricalWassersteinTwo_rows _
    (fun i => measurable_nativeAMPPathTrajectoryRow C α hα f H hf A X₀ G ν hA hX₀ hG n i) ρ

end Path
end AmpLean
