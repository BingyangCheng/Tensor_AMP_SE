import AmpLean.CoreFeatureFactorization
import AmpLean.SourcePopulationPSD

/-! A PSD joint query Gram produces a PSD general-core covariance history.
The proof uses finite square-root Gram realizations and includes singular
Grams, independently of any empirical state-evolution conclusion. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2400000

section History
variable {M O T : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [Fintype T]
    [∀ m, Fintype (P m)]

noncomputable def nativeHistoryCovariance
    (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (Q : (m : M) → Matrix (T × P m) (T × P m) ℝ) :
    Matrix (T × O) (T × O) ℝ :=
  fun sa tb => coreCovarianceMap C α
    (fun m => matrixEuclidean (fun p q => Q m (sa.1,p) (tb.1,q))) (sa.2,tb.2)

theorem nativeHistoryCovariance_posSemidef
    (C : O → ((m : M) → P m) → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (Q : (m : M) → Matrix (T × P m) (T × P m) ℝ)
    (hQ : ∀ m, (Q m).PosSemidef) :
    (nativeHistoryCovariance C α Q).PosSemidef := by
  classical
  let X := fun (m : M) (s : T) (i : T × P m) (p : P m) => (hQ m).sqrt i (s,p)
  have hgram (m : M) (s t : T) :
      nativeCrossGram (X m s) (X m t) =
        matrixEuclidean (fun p q => Q m (s,p) (t,q)) := by
    have ht : (hQ m).sqrt.transpose = (hQ m).sqrt := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
        (hQ m).posSemidef_sqrt.isHermitian
    ext pq
    rcases pq with ⟨p,q⟩
    change ((hQ m).sqrt.transpose * (hQ m).sqrt) (s,p) (t,q) = Q m (s,p) (t,q)
    rw [ht, (hQ m).sqrt_mul_self]
  let F : ((m : M) → T × P m) → (T × O) → ℝ :=
    fun i sa => nativeCoreFeature C (fun m => X m sa.1) i sa.2
  have he : nativeHistoryCovariance C α Q =
      α • Matrix.of (fun sa tb => nativeCrossGram F F (sa,tb)) := by
    ext sa tb
    rcases sa with ⟨s,a⟩
    rcases tb with ⟨t,b⟩
    change coreCovarianceMap C α
      (fun m => matrixEuclidean (fun p q => Q m (s,p) (t,q))) (a,b) = _
    simp_rw [← hgram]
    rw [coreCovarianceMap_crossGram]
    rfl
  rw [he]
  have h := nativeCrossGram_self_posSemidef (Matrix.of F)
  change Matrix.PosSemidef (Matrix.of (fun sa tb => nativeCrossGram F F (sa,tb))) at h
  refine ⟨?_, fun x => ?_⟩
  · change Matrix.conjTranspose _ = _
    rw [Matrix.conjTranspose_smul,h.1]
    simp
  · rw [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg hα (h.2 x)

theorem nativeHistoryCovariance_integral_posSemidef {E : M → Type*}
    [∀ m, MeasurableSpace (E m)]
    (C : O → ((m : M) → P m) → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (μ : (m : M) → Measure (E m))
    (x : (m : M) → T → E m → P m → ℝ)
    (hint : ∀ m s t p q, Integrable (fun e => x m s e p * x m t e q) (μ m)) :
    (nativeHistoryCovariance C α
      (fun m sp tq => ∫ e, x m sp.1 e sp.2*x m tq.1 e tq.2 ∂μ m)).PosSemidef := by
  apply nativeHistoryCovariance_posSemidef C α hα
  intro m
  simpa only [one_mul] using
    weightedIntegralQueryGram_posSemidef (μ m) (fun (sp : T × P m) e => x m sp.1 e sp.2)
      (fun sp tq => hint m sp.1 tq.1 sp.2 tq.2) 1 zero_le_one

end History
end AmpLean
