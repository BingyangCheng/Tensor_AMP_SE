import AmpLean.NativeAMPPathMeasurability
import AmpLean.NativeHistoryCoefficientLimits

/-! The full empirical coefficient family and its maximal error are
measurable for the actual finite-system AMP with random covariance inputs. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3600000

theorem measurable_nativeHistoryCoefficientError {Sample S : Type*} {P : S → Type*}
    [MeasurableSpace Sample] [Fintype S] [∀ n, Fintype (P n)] {H : ℕ}
    (X : Sample → NativeHistoryCoefficientValues P H) (hX : Measurable X)
    (x : NativeHistoryCoefficientValues P H) :
    Measurable (fun ω => nativeHistoryCoefficientError (X ω) x) := by
  have h1 (q : Fin H × S) : Measurable (fun ω => (X ω).1 q) :=
    (measurable_pi_apply q).comp (measurable_fst.comp hX)
  have h2 (q : (Fin (H+1) × Fin (H+1)) × S) : Measurable (fun ω => (X ω).2 q) :=
    (measurable_pi_apply q).comp (measurable_snd.comp hX)
  have hM : Measurable (fun ω => fun q : Fin H × S => dist ((X ω).1 q).1 (x.1 q).1) :=
    measurable_pi_iff.mpr (fun q => (measurable_fst.comp (h1 q)).dist measurable_const)
  have hQ : Measurable (fun ω => fun q : (Fin (H+1) × Fin (H+1)) × S =>
      dist ((X ω).2 q) (x.2 q)) :=
    measurable_pi_iff.mpr (fun q => (h2 q).dist measurable_const)
  have hK : Measurable (fun ω => fun q : Fin H × S => dist ((X ω).1 q).2.1 (x.1 q).2.1) :=
    measurable_pi_iff.mpr (fun q =>
      (measurable_fst.comp (measurable_snd.comp (h1 q))).dist measurable_const)
  have hJO : Measurable (fun ω => fun q : Fin H × S =>
      dist ((X ω).1 q).2.2.1 (x.1 q).2.2.1 +
      dist ((X ω).1 q).2.2.2 (x.1 q).2.2.2) :=
    measurable_pi_iff.mpr (fun q =>
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (h1 q)))).dist measurable_const).add
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (h1 q)))).dist measurable_const))
  exact ((hM.norm.add hQ.norm).add hK.norm).add hJO.norm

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
theorem measurable_nativeAMPPathHistoryCoefficients :
    Measurable (fun ω => nativeAMPHistoryCoefficients C α f (A ω) H
      (nativeAMPPath C α hα f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)))) := by
  let z := fun ω => nativeAMPPath C α hα f (A ω) (X₀ ω)
    (nativeModeGaussianField C ν (G ω))
  have hz (t : ℕ) (ht : t ≤ H) : NativeAMPStateMeasurable (fun ω => z ω t) :=
    nativeAMPPath_measurable_components C α hα f H hf A X₀ G ν hA hX₀ hG t ht
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro q
    have ht : q.1.val ≤ H := by omega
    have hM := measurable_nativeOverlap (fun ω => A ω q.2)
      (fun ω => (z ω q.1).current q.2) ((measurable_pi_apply q.2).comp hA) ((hz q.1 ht).2.1 q.2)
    have hK := measurable_nativeModeCovarianceMap C α
      (fun ω m => nativeOverlap ((z ω q.1).current m) ((z ω q.1).current m))
      (fun m => measurable_nativeOverlap _ _ ((hz q.1 ht).2.1 m) ((hz q.1 ht).2.1 m)) q.2
    have hJ := measurable_nativeAMPJacobian f H hf q.1 ht (fun ω => z ω q.1) (hz q.1 ht) q.2
    have hΩ := measurable_nativeAMPReaction C α f H hf q.1 ht (fun ω => z ω q.1) (hz q.1 ht) q.2
    exact hM.prodMk (hK.prodMk (hJ.prodMk hΩ))
  · apply measurable_pi_iff.mpr
    intro q
    exact measurable_nativeOverlap _ _
      ((hz q.1.1 (by omega)).2.1 q.2) ((hz q.1.2 (by omega)).2.1 q.2)

include hf hA hX₀ hG
theorem measurable_nativeAMPPathHistoryCoefficientError
    (x : NativeHistoryCoefficientValues P H) :
    Measurable (fun ω => nativeHistoryCoefficientError
      (nativeAMPHistoryCoefficients C α f (A ω) H
        (nativeAMPPath C α hα f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω)))) x) :=
  measurable_nativeHistoryCoefficientError _
    (measurable_nativeAMPPathHistoryCoefficients C α hα f H hf A X₀ G ν hA hX₀ hG) x

include hf hA hX₀ hG
theorem measurable_nativeAMPPathPL2Average
    (n : S) (ψ : EuclideanSpace ℝ (NativeTrajectoryIndex (P n) H) → ℝ)
    (hψ : Measurable ψ) :
    Measurable (fun ω => finiteRowAverage (fun i => ψ
      (nativeTrajectoryRow (A ω)
        (nativeAMPPath C α hα f (A ω) (X₀ ω) (nativeModeGaussianField C ν (G ω))) n H i))) := by
  unfold finiteRowAverage
  apply measurable_const.mul
  exact Finset.measurable_sum _ (fun i _ => hψ.comp
    (measurable_nativeAMPPathTrajectoryRow C α hα f H hf A X₀ G ν hA hX₀ hG n i))

end Path
end AmpLean
