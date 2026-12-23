import AmpLean.NativePopulationReadouts
import AmpLean.NativeCoreCoordinates

/-! A native SE stage stores deterministic coefficients and a joint Gaussian
history factor. The next stage is built from actual row integrals. Its PSD
covariance proof, including singular kernels, is supplied by those integrals. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2200000

structure NativePopulationStage {S : Type*} (P : S → Type*) [∀ n, Fintype (P n)] (t : ℕ) where
  mean : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n)
  covarianceInput : ℕ → (n : S) → NativeCovariance (P n)
  factor : (n : S) → Matrix (Fin t × P n) (Fin t × P n) ℝ

noncomputable def nativePopulationEmpty {S : Type*} (P : S → Type*) [∀ n, Fintype (P n)] :
    NativePopulationStage P 0 where
  mean := 0
  covarianceInput := fun _ _ => ⟨0,by simpa using
    (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix _ _ ℝ))⟩
  factor := fun _ => 0

section Stage
variable {S : Type*} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ))
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    {t : ℕ} (z : NativePopulationStage P t)

noncomputable def nativePopulationIterateGram (n : S) :
    Matrix (Fin (t+1) × P n) (Fin (t+1) × P n) ℝ :=
  fun sp rq => ∫ x,
    nativePopulationIterate (f n) (fun r => z.mean r n) (fun r => z.covarianceInput r n) t sp.1 x sp.2 *
    nativePopulationIterate (f n) (fun r => z.mean r n) (fun r => z.covarianceInput r n) t rq.1 x rq.2
      ∂euclideanGaussianRowLaw (η n) (z.factor n)

noncomputable def nativePopulationSignalMomentAt (s : Fin (t+1)) (n : S) : EuclideanSpace ℝ (P n × P n) :=
  matrixEuclidean (fun a b => ∫ x,
    x (Sum.inl (Sum.inl a)) *
    nativePopulationIterate (f n) (fun r => z.mean r n) (fun r => z.covarianceInput r n) t s x b
      ∂euclideanGaussianRowLaw (η n) (z.factor n))

noncomputable def nativePopulationSignalMoment (n : S) : EuclideanSpace ℝ (P n × P n) :=
  nativePopulationSignalMomentAt η f z (Fin.last t) n

noncomputable def nativePopulationNextKernel (n : S) :
    Matrix (Fin (t+1) × P n) (Fin (t+1) × P n) ℝ :=
  nativeHistoryCovariance (nativeModeCore C n) (α n)
    (fun m : {m : S // m ≠ n} => nativePopulationIterateGram η f z m)

variable [∀ n, IsProbabilityMeasure (η n)]
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n))
    (hf : ∀ n r, r < t → NativeRowMapRegular (f n r))

include hη hf

omit [Fintype S] [DecidableEq S] in
theorem nativePopulationSignal_product_integrable (n : S) (s : Fin (t+1)) (p q : P n) :
    Integrable (fun x => x (Sum.inl (Sum.inl p)) *
      nativePopulationIterate (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) t s x q)
      (euclideanGaussianRowLaw (η n) (z.factor n)) := by
  obtain ⟨L,hL⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ t (hf n) s q
  exact (euclideanGaussianRow_query_memLp (η n) (z.factor n) (hη n)
    (euclidean_coordinate_lipschitz (Sum.inl (Sum.inl p)))).integrable_mul
      (euclideanGaussianRow_query_memLp (η n) (z.factor n) (hη n) hL)

omit [Fintype S] [DecidableEq S] in
theorem nativePopulationIterate_product_integrable (n : S)
    (s r : Fin (t+1)) (p q : P n) :
    Integrable (fun x =>
      nativePopulationIterate (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) t s x p *
      nativePopulationIterate (f n) (fun u => z.mean u n) (fun u => z.covarianceInput u n) t r x q)
      (euclideanGaussianRowLaw (η n) (z.factor n)) := by
  obtain ⟨L,hL⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ t (hf n) s p
  obtain ⟨K,hK⟩ := nativePopulationIterate_coordinate_lipschitz (f n) _ _ t (hf n) r q
  exact (euclideanGaussianRow_query_memLp (η n) (z.factor n) (hη n) hL).integrable_mul
    (euclideanGaussianRow_query_memLp (η n) (z.factor n) (hη n) hK)

theorem nativePopulationNextKernel_posSemidef (hα : ∀ n, 0 ≤ α n) (n : S) :
    (nativePopulationNextKernel C α η f z n).PosSemidef := by
  apply nativeHistoryCovariance_integral_posSemidef (nativeModeCore C n) (α n) (hα n)
    (fun m : {m : S // m ≠ n} => euclideanGaussianRowLaw (η m) (z.factor m))
    (fun m s x p => nativePopulationIterate (f m) (fun r => z.mean r m)
      (fun r => z.covarianceInput r m) t s x p)
  intro m s r p q
  exact nativePopulationIterate_product_integrable η f z hη hf m s r p q

noncomputable def nativePopulationStep (hα : ∀ n, 0 ≤ α n) : NativePopulationStage P (t+1) := by
  classical
  exact {
  mean := Function.update z.mean t (nativeModeCovarianceMap C α · (nativePopulationSignalMoment η f z))
  covarianceInput := Function.update z.covarianceInput t (fun n =>
    ⟨matrixEuclidean (fun p q => nativePopulationNextKernel C α η f z n (Fin.last t,p) (Fin.last t,q)),
      (nativePopulationNextKernel_posSemidef C α η f z hη hf hα n).submatrix (fun p => (Fin.last t,p))⟩)
  factor := fun n => totalPSDSqrt (nativePopulationNextKernel C α η f z n) }

theorem nativePopulationStep_factor_covariance (hα : ∀ n, 0 ≤ α n) (n : S) :
    let w := nativePopulationStep C α η f z hη hf hα;
    w.factor n * (w.factor n).transpose = nativePopulationNextKernel C α η f z n := by
  classical
  dsimp only [nativePopulationStep]
  have hK := nativePopulationNextKernel_posSemidef C α η f z hη hf hα n
  have ht : hK.sqrt.transpose = hK.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hK.posSemidef_sqrt.isHermitian
  rw [totalPSDSqrt_of_posSemidef _ hK,ht,hK.sqrt_mul_self]

theorem nativePopulationStep_mean_new (hα : ∀ n, 0 ≤ α n) (n : S) :
    (nativePopulationStep C α η f z hη hf hα).mean t n =
      nativeModeCovarianceMap C α n (nativePopulationSignalMoment η f z) :=
  congrFun (Function.update_self t _ z.mean) n

theorem nativePopulationStep_mean_old (hα : ∀ n, 0 ≤ α n) (r : ℕ) (hr : r < t) (n : S) :
    (nativePopulationStep C α η f z hη hf hα).mean r n = z.mean r n := by
  exact congrFun (Function.update_of_ne (Nat.ne_of_lt hr) _ _) n

theorem nativePopulationStep_covariance_new (hα : ∀ n, 0 ≤ α n) (n : S) :
    ((nativePopulationStep C α η f z hη hf hα).covarianceInput t n).val =
      nativeModeCovarianceMap C α n
        (fun m => matrixEuclidean (fun p q => nativePopulationIterateGram η f z m (Fin.last t,p) (Fin.last t,q))) := by
  change ((Function.update z.covarianceInput t _) t n).val = _
  rw [Function.update_self]
  rfl

theorem nativePopulationStep_covariance_old (hα : ∀ n, 0 ≤ α n) (r : ℕ) (hr : r < t) (n : S) :
    (nativePopulationStep C α η f z hη hf hα).covarianceInput r n = z.covarianceInput r n := by
  exact congrFun (Function.update_of_ne (Nat.ne_of_lt hr) _ _) n

end Stage
end AmpLean
