import AmpLean.NativeAMPRecursion
import AmpLean.SourceWassersteinInitialization
import AmpLean.CoreReactionStability

/-! Finite native rows, empirical overlaps, covariance inputs, actual
denoiser Jacobians and tensor fields are measurable from their inputs.
No limiting row law or state-evolution conclusion is used. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 3200000

instance nativeCovariance_borelSpace {P : Type*} [Fintype P] :
    BorelSpace (NativeCovariance P) := Subtype.borelSpace _

theorem measurable_nativeRow {Sample I P : Type*}
    [MeasurableSpace Sample] [Fintype P]
    (X : Sample → I → P → ℝ) (hX : Measurable X) (i : I) :
    Measurable (fun ω => nativeRow (X ω) i) :=
  (euclideanStaticCoordinates P).continuous.measurable.comp
    ((measurable_pi_apply i).comp hX)

theorem measurable_nativeOverlap {Sample I P Q : Type*}
    [MeasurableSpace Sample] [Fintype I] [Fintype P] [Fintype Q]
    (X : Sample → I → P → ℝ) (Y : Sample → I → Q → ℝ)
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => nativeOverlap (X ω) (Y ω)) := by
  have hx (i : I) (a : P) : Measurable (fun ω => X ω i a) :=
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hX)
  have hy (i : I) (a : Q) : Measurable (fun ω => Y ω i a) :=
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hY)
  have hg : Measurable (fun ω => nativeCrossGram (X ω) (Y ω)) := by
    apply (euclideanStaticCoordinates (P × Q)).continuous.measurable.comp
    apply measurable_pi_iff.mpr
    intro ab
    change Measurable (fun ω => ∑ i, X ω i ab.1 * Y ω i ab.2)
    exact Finset.measurable_sum _ (fun i _ => (hx i ab.1).mul (hy i ab.2))
  exact measurable_const.smul hg

theorem measurable_nativeAverageJacobian {Sample I P : Type*}
    [MeasurableSpace Sample] [Fintype I] [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (hf : NativeRowMapRegular f)
    (B : Sample → I → P → ℝ) (S : Sample → NativeCovariance P)
    (hB : Measurable B) (hS : Measurable S) :
    Measurable (fun ω => nativeAverageJacobian f (B ω) (S ω)) := by
  have hj (i : I) : Measurable (fun ω => nativeFieldJacobian f (nativeRow (B ω) i) (S ω)) :=
    hf.continuous_jacobian.measurable.comp
      ((measurable_nativeRow B hB i).prodMk hS)
  have he (ω : Sample) : nativeAverageJacobian f (B ω) (S ω) =
      (Fintype.card I : ℝ)⁻¹ • ∑ i, nativeFieldJacobian f (nativeRow (B ω) i) (S ω) := by
    unfold nativeAverageJacobian nativeRowAverage
    congr 1
  simp_rw [he]
  exact measurable_const.smul (Finset.measurable_sum _ (fun i _ => hj i))

theorem measurable_nativeRightMultiply {Sample I P Q : Type*}
    [MeasurableSpace Sample] [Fintype P] [Fintype Q]
    (X : Sample → I → P → ℝ) (K : Sample → EuclideanSpace ℝ (P × Q))
    (hX : Measurable X) (hK : Measurable K) :
    Measurable (fun ω => nativeRightMultiply (X ω) (K ω)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro b
  exact Finset.measurable_sum _ (fun a _ =>
    ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp hX)).mul
      ((EuclideanSpace.proj (a,b)).continuous.measurable.comp hK))

section Mode
variable {Sample S : Type*} {I P : S → Type*}
    [MeasurableSpace Sample] [Fintype S] [DecidableEq S]
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]

theorem measurable_nativeModeCovarianceMap
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (Q : Sample → (n : S) → EuclideanSpace ℝ (P n × P n))
    (hQ : ∀ n, Measurable (fun ω => Q ω n)) (n : S) :
    Measurable (fun ω => nativeModeCovarianceMap C α n (Q ω)) :=
  (coreCovarianceMap (nativeModeCore C n) (α n)).cont.measurable.comp
    (measurable_pi_iff.mpr (fun m : {m : S // m ≠ n} => hQ m))

theorem measurable_nativeEmpiricalCovariance
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (X : Sample → NativeArrays I P) (hX : ∀ n, Measurable (fun ω => X ω n)) (n : S) :
    Measurable (fun ω => nativeEmpiricalCovariance C α hα (X ω) n) :=
  (measurable_nativeModeCovarianceMap C α _
    (fun m => measurable_nativeOverlap _ _ (hX m) (hX m)) n).subtype_mk

theorem measurable_nativeModeReactionMap
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (Q J : Sample → (n : S) → EuclideanSpace ℝ (P n × P n))
    (hQ : ∀ n, Measurable (fun ω => Q ω n))
    (hJ : ∀ n, Measurable (fun ω => J ω n)) (n : S) :
    Measurable (fun ω => nativeModeReactionMap C α n (Q ω) (J ω)) := by
  have hq (m : S) (ab : P m × P m) : Measurable (fun ω => Q ω m ab) :=
    (EuclideanSpace.proj ab).continuous.measurable.comp (hQ m)
  have hj (m : S) (ab : P m × P m) : Measurable (fun ω => J ω m ab) :=
    (EuclideanSpace.proj ab).continuous.measurable.comp (hJ m)
  have he : (fun ω => nativeModeReactionMap C α n (Q ω) (J ω)) =
      fun ω => euclideanStaticCoordinates (P n × P n) (fun ab =>
        ∑ m : {m : S // m ≠ n}, α n * ∑ p, ∑ q,
          nativeModeCore C n ab.1 p * nativeModeCore C n ab.2 q *
            J ω m (p m,q m) * ∏ k ∈ Finset.univ.erase m, Q ω k (p k,q k)) := by
    funext ω
    ext ab
    rcases ab with ⟨a,b⟩
    exact coreReactionMap_apply _ _ _ _ a b
  rw [he]
  apply (euclideanStaticCoordinates (P n × P n)).continuous.measurable.comp
  apply measurable_pi_iff.mpr
  intro ab
  fun_prop

theorem measurable_nativeModeGaussianField
    (C : ((n : S) → P n) → ℝ) (ν : ℝ)
    (G : Sample → ((n : S) → I n) → ℝ) (X : Sample → NativeArrays I P)
    (hG : Measurable G) (hX : ∀ n, Measurable (fun ω => X ω n)) (n : S) :
    Measurable (fun ω => nativeModeGaussianField C ν (G ω) (X ω) n) := by
  have hx (m : S) (i : I m) (a : P m) : Measurable (fun ω => X ω m i a) :=
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (hX m))
  have hg (i : (n : S) → I n) : Measurable (fun ω => G ω i) :=
    (measurable_pi_apply i).comp hG
  unfold nativeModeGaussianField nativeGaussianField nativeCoreFeature
  fun_prop

end Mode
end AmpLean
