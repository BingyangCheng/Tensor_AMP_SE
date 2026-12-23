import AmpLean.NativePopulationConsistency

/-! The mean and single-time covariance inputs in the causal construction
are identified with moments under the constructed stage's own Gaussian law.
Their matching equalities are preserved when a new history level is added. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2400000
attribute [local irreducible] nativePopulationStep nativePopulationNextKernel
  coreCovarianceMap nativePopulationIterate nativeModeCovarianceMap

section Coefficients
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))

def NativePopulationCoefficientConsistent {t : ℕ} (z : NativePopulationStage P t) : Prop :=
  ∀ (s : Fin t) n,
    z.mean s.val n = nativeModeCovarianceMap C α n
      (nativePopulationSignalMomentAt η f z s.castSucc) ∧
    (z.covarianceInput s.val n).val = nativeModeCovarianceMap C α n
      (fun m => matrixEuclidean (fun p q => nativePopulationIterateGram η f z m
        (s.castSucc,p) (s.castSucc,q)))

theorem nativePopulationEmpty_coefficient_consistent :
    NativePopulationCoefficientConsistent C α η f (nativePopulationEmpty P) := by
  intro s n
  exact s.elim0

variable [∀ n, IsProbabilityMeasure (η n)]
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n))
    {t : ℕ} (z : NativePopulationStage P t)
    (hf : ∀ n r, r < t → NativeRowMapRegular (f n r)) (hα : ∀ n, 0 ≤ α n)
    (hz : NativePopulationCovarianceConsistent C α η f z)

include hη hf hα hz

theorem nativePopulationStep_signalMoment_prefix (s : Fin (t+1)) (n : S) :
    nativePopulationSignalMomentAt η f (nativePopulationStep C α η f z hη hf hα) s.castSucc n =
      nativePopulationSignalMomentAt η f z s n := by
  let w := nativePopulationStep C α η f z hη hf hα
  have hx (x : EuclideanSpace ℝ (NativePopulationIndex (P n) (t+1))) :
      nativePopulationIterate (f n) (fun u => w.mean u n) (fun u => w.covarianceInput u n) (t+1) s.castSucc x =
      nativePopulationIterate (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) t s
        (nativePopulationRestrict t x) :=
    nativePopulationIterate_prefix (f n) _ _ _ _ t
      (fun u hu => nativePopulationStep_mean_old C α η f z hη hf hα u hu n)
      (fun u hu => nativePopulationStep_covariance_old C α η f z hη hf hα u hu n) s x
  ext ab
  change (∫ x, x (Sum.inl (Sum.inl ab.1)) *
    nativePopulationIterate (f n) (fun u => w.mean u n) (fun u => w.covarianceInput u n) (t+1) s.castSucc x ab.2
      ∂euclideanGaussianRowLaw (η n) (w.factor n)) = _
  simp_rw [hx]
  obtain ⟨L,hL⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ t (hf n) s ab.2
  exact euclideanGaussian_query_product_prefix (η n) (w.factor n) (z.factor n)
    (fun sp : Fin t × P n => (sp.1.castSucc,sp.2))
    (nativePopulationStep_covariance_prefix C α η f hη z hf hα hz n) _ _
    (euclidean_coordinate_lipschitz (Sum.inl (Sum.inl ab.1))).continuous.measurable
      hL.continuous.measurable

theorem nativePopulationStep_coefficient_consistent
    (hc : NativePopulationCoefficientConsistent C α η f z) :
    NativePopulationCoefficientConsistent C α η f (nativePopulationStep C α η f z hη hf hα) := by
  let w := nativePopulationStep C α η f z hη hf hα
  have hM (s : Fin (t+1)) :
      (nativePopulationSignalMomentAt η f w s.castSucc) = nativePopulationSignalMomentAt η f z s := by
    funext n
    exact nativePopulationStep_signalMoment_prefix C α η f hη z hf hα hz s n
  have hQ (s : Fin (t+1)) :
      (fun m => matrixEuclidean (fun p q => nativePopulationIterateGram η f w m
        (s.castSucc,p) (s.castSucc,q))) =
      (fun m => matrixEuclidean (fun p q => nativePopulationIterateGram η f z m (s,p) (s,q))) := by
    funext m
    ext ab
    exact nativePopulationStep_iterateGram_prefix C α η f hη z hf hα hz m s s ab.1 ab.2
  intro s n
  rw [hM s,hQ s]
  by_cases hs : s.val < t
  · let r : Fin t := ⟨s.val,hs⟩
    have he : s = r.castSucc := Fin.ext rfl
    rw [he]
    exact ⟨(nativePopulationStep_mean_old C α η f z hη hf hα r.val r.isLt n).trans (hc r n).1,
      (congrArg Subtype.val (nativePopulationStep_covariance_old C α η f z hη hf hα r.val r.isLt n)).trans (hc r n).2⟩
  · have he : s = Fin.last t := Fin.ext (by change s.val = t; omega)
    rw [he]
    exact ⟨nativePopulationStep_mean_new C α η f z hη hf hα n,
      nativePopulationStep_covariance_new C α η f z hη hf hα n⟩

end Coefficients
end AmpLean
