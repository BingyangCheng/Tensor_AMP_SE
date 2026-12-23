import AmpLean.NativePopulationStages
import AmpLean.NativePopulationPrefixReadouts

/-! The causal covariance construction preserves every old Gaussian marginal
and iterate Gram. Covariance consistency is an inductive invariant of the
constructed stages, rather than a population matching premise. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2400000
attribute [local irreducible] nativePopulationStep nativePopulationNextKernel
  coreCovarianceMap nativePopulationIterate

section Consistency
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))

def NativePopulationCovarianceConsistent {t : ℕ} (z : NativePopulationStage P t) : Prop :=
  ∀ n (sp rq : Fin t × P n), (z.factor n * (z.factor n).transpose) sp rq =
    nativePopulationNextKernel C α η f z n (sp.1.castSucc,sp.2) (rq.1.castSucc,rq.2)

theorem nativePopulationEmpty_covariance_consistent :
    NativePopulationCovarianceConsistent C α η f (nativePopulationEmpty P) := by
  intro n sp rq
  exact sp.1.elim0

variable [∀ n, IsProbabilityMeasure (η n)]
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n))
    {t : ℕ} (z : NativePopulationStage P t)
    (hf : ∀ n r, r < t → NativeRowMapRegular (f n r)) (hα : ∀ n, 0 ≤ α n)
    (hz : NativePopulationCovarianceConsistent C α η f z)

include hη hf hα hz

theorem nativePopulationStep_covariance_prefix (n : S) (sp rq : Fin t × P n) :
    let w := nativePopulationStep C α η f z hη hf hα;
    (w.factor n * (w.factor n).transpose) (sp.1.castSucc,sp.2) (rq.1.castSucc,rq.2) =
      (z.factor n * (z.factor n).transpose) sp rq := by
  dsimp only
  rw [nativePopulationStep_factor_covariance]
  exact (hz n sp rq).symm

theorem nativePopulationStep_rowLaw_prefix (n : S) :
    let w := nativePopulationStep C α η f z hη hf hα;
    (euclideanGaussianRowLaw (η n) (w.factor n)).map (nativePopulationRestrict t) =
      euclideanGaussianRowLaw (η n) (z.factor n) := by
  dsimp only
  exact euclideanGaussianRowLaw_restrict_eq (η n)
    ((nativePopulationStep C α η f z hη hf hα).factor n) (z.factor n)
    (fun sp : Fin t × P n => (sp.1.castSucc,sp.2))
    (nativePopulationStep_covariance_prefix C α η f hη z hf hα hz n)

theorem nativePopulationStep_iterateGram_prefix (n : S) (s r : Fin (t+1)) (p q : P n) :
    nativePopulationIterateGram η f (nativePopulationStep C α η f z hη hf hα) n
        (s.castSucc,p) (r.castSucc,q) = nativePopulationIterateGram η f z n (s,p) (r,q) := by
  let w := nativePopulationStep C α η f z hη hf hα
  have hx (s : Fin (t+1)) (x : EuclideanSpace ℝ (NativePopulationIndex (P n) (t+1))) :
      nativePopulationIterate (f n) (fun u => w.mean u n) (fun u => w.covarianceInput u n) (t+1) s.castSucc x =
      nativePopulationIterate (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) t s
        (nativePopulationRestrict t x) :=
    nativePopulationIterate_prefix (f n) _ _ _ _ t
      (fun u hu => nativePopulationStep_mean_old C α η f z hη hf hα u hu n)
      (fun u hu => nativePopulationStep_covariance_old C α η f z hη hf hα u hu n) s x
  change (∫ x, nativePopulationIterate (f n) (fun u => w.mean u n) (fun u => w.covarianceInput u n) (t+1) s.castSucc x p *
    nativePopulationIterate (f n) (fun u => w.mean u n) (fun u => w.covarianceInput u n) (t+1) r.castSucc x q
      ∂euclideanGaussianRowLaw (η n) (w.factor n)) = _
  simp_rw [hx]
  obtain ⟨Ls,hs⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ t (hf n) s p
  obtain ⟨Lr,hr⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ t (hf n) r q
  exact euclideanGaussian_query_product_prefix (η n) (w.factor n) (z.factor n)
    (fun sp : Fin t × P n => (sp.1.castSucc,sp.2))
    (nativePopulationStep_covariance_prefix C α η f hη z hf hα hz n) _ _
    hs.continuous.measurable hr.continuous.measurable

theorem nativePopulationStep_kernel_prefix (n : S) (s r : Fin (t+1)) (p q : P n) :
    nativePopulationNextKernel C α η f (nativePopulationStep C α η f z hη hf hα) n
        (s.castSucc,p) (r.castSucc,q) = nativePopulationNextKernel C α η f z n (s,p) (r,q) := by
  simp only [nativePopulationNextKernel,nativeHistoryCovariance]
  apply congrArg (fun E => coreCovarianceMap (nativeModeCore C n) (α n) E (p,q))
  funext m
  ext ab
  exact nativePopulationStep_iterateGram_prefix C α η f hη z hf hα hz m s r ab.1 ab.2

theorem nativePopulationStep_covariance_consistent :
    NativePopulationCovarianceConsistent C α η f (nativePopulationStep C α η f z hη hf hα) := by
  intro n sp rq
  rw [nativePopulationStep_kernel_prefix C α η f hη z hf hα hz n sp.1 rq.1 sp.2 rq.2,
    nativePopulationStep_factor_covariance]

end Consistency
end AmpLean
