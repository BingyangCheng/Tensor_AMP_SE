import AmpLean.NativeStateRows
import AmpLean.NativeAMPPathBounds

/-! The average of the genuine field Jacobian converges under the state
row law. The covariance is the deterministic PSD value actually supplied
to the oracle denoiser, including at singular inputs. -/

open MeasureTheory Filter
open scoped Topology NNReal
namespace AmpLean
set_option maxHeartbeats 2600000

noncomputable def nativeStateJacobianMoment {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (K : NativeCovariance P) (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P))) :
    EuclideanSpace ℝ (P × P) :=
  matrixEuclidean (fun a b => ∫ x, nativeFieldJacobian f (nativeStateBlock 3 x) K (a,b) ∂ρ)

theorem nativeFieldJacobian_fixed_lipschitz {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (hf : NativeRowMapRegular f) (K : NativeCovariance P) :
    ∃ L : ℝ≥0, LipschitzWith L (fun b => nativeFieldJacobian f b K) := by
  obtain ⟨L,hL⟩ := hf ‖K.val‖ (norm_nonneg _)
  let J : ℝ≥0 := ⟨Real.sqrt (Fintype.card P : ℝ)*L,
    mul_nonneg (Real.sqrt_nonneg _) hL.constant_nonneg⟩
  refine ⟨J,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro b c
  simpa only [dist_eq_norm, sub_self, norm_zero, add_zero] using
    hL.jacobian_difference b c K K le_rfl le_rfl

theorem nativeStateJacobian_test_lipschitz {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (hf : NativeRowMapRegular f) (K : NativeCovariance P) (ab : P × P) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin 4 × P) => nativeFieldJacobian f (nativeStateBlock 3 x) K ab) := by
  obtain ⟨L,hL⟩ := nativeFieldJacobian_fixed_lipschitz f hf K
  let A : EuclideanSpace ℝ (Fin 4 × P) →L[ℝ] EuclideanSpace ℝ P := nativeStateBlock 3
  refine ⟨L*‖A‖₊,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  have hb := (hL.comp A.lipschitz).dist_le_mul x y
  have he := PiLp.norm_apply_le (nativeFieldJacobian f (A x) K-nativeFieldJacobian f (A y) K) ab
  rw [dist_eq_norm] at hb
  exact (show dist (nativeFieldJacobian f (A x) K ab) (nativeFieldJacobian f (A y) K ab) ≤
    ‖nativeFieldJacobian f (A x) K-nativeFieldJacobian f (A y) K‖ from by
      simpa only [Real.dist_eq, Real.norm_eq_abs, PiLp.sub_apply] using he).trans hb

theorem nativeAverageJacobian_stateRow_limit
    {Ω : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k n, Fintype (I k n)] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Ω k → NativeArrays (I k) P)
    (z : (k : ℕ) → Ω k → NativeAMPState (I k) P)
    (n : S) (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : PseudoLipschitzTwoRowLimit μ (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) ρ)
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : NativeRowMapRegular f) (K : NativeCovariance (P n)) :
    ProbabilityLimit μ (fun k ω => nativeAverageJacobian f ((z k ω).previousField n) K)
      (nativeStateJacobianMoment f K ρ) := by
  apply probabilityLimit_euclidean_coordinates
  intro ab
  obtain ⟨L,hL⟩ := nativeStateJacobian_test_lipschitz f hf K ab
  have h := hrow _ L (lipschitz_pseudoLipschitzTwo hL)
  have he (k : ℕ) (ω : Ω k) (i : I k n) :
      nativeStateBlock 3 (nativeStateRow (A k ω) (z k ω) n i) =
        nativeRow ((z k ω).previousField n) i := by
    rw [nativeStateBlock_row]
    simp [nativeStateArray]
  simpa only [he, nativeStateJacobianMoment, matrixEuclidean, WithLp.equiv_symm_pi_apply,
    nativeAverageJacobian, nativeRowAverage_apply, finiteRowAverage] using h

noncomputable def nativeOracleSavedCovariance {S : Type*} {P : S → Type*}
    [∀ n, Fintype (P n)] (K : ℕ → (n : S) → NativeCovariance (P n)) :
    ℕ → (n : S) → NativeCovariance (P n)
  | 0, _ => ⟨0, by simpa using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix _ _ ℝ))⟩
  | t+1, n => K t n

theorem nativeOraclePath_covariance_before {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) (t : ℕ) (n : S) :
    (nativeOraclePath f Θ Ω K A X₀ H t).previousCovariance n = nativeOracleSavedCovariance K t n := by
  cases t <;> rfl

noncomputable def nativeStatePopulationJacobian {S : Type*} {P : S → Type*}
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (t : ℕ) (n : S)
    (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P n))) : EuclideanSpace ℝ (P n × P n) :=
  if t = 0 then 0 else nativeStateJacobianMoment (f n (t-1)) (nativeOracleSavedCovariance K t n) ρ

theorem nativeAMPJacobian_stateRow_limit
    {Ω : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k n, Fintype (I k n)] [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Ω k → NativeArrays (I k) P)
    (z : (k : ℕ) → Ω k → NativeAMPState (I k) P)
    (n : S) (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : PseudoLipschitzTwoRowLimit μ (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) ρ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (K : ℕ → (n : S) → NativeCovariance (P n)) (t : ℕ)
    (hf : t ≠ 0 → NativeRowMapRegular (f n (t-1)))
    (hK : ∀ k ω, (z k ω).previousCovariance n = nativeOracleSavedCovariance K t n) :
    ProbabilityLimit μ (fun k ω => nativeAMPJacobian f t (z k ω) n)
      (nativeStatePopulationJacobian f K t n ρ) := by
  by_cases ht : t = 0
  · subst t
    intro ε hε
    change Tendsto (fun k => (μ k).real {ω : Ω k | ε ≤ dist
      (0 : EuclideanSpace ℝ (P n × P n)) 0}) atTop (𝓝 0)
    have he (k : ℕ) : {ω : Ω k | ε ≤ dist (0 : EuclideanSpace ℝ (P n × P n)) 0} = ∅ := by
      simp [hε.not_le]
    simp only [he, measureReal_empty]
    exact tendsto_const_nhds
  · simp only [nativeAMPJacobian, nativeStatePopulationJacobian, if_neg ht, hK]
    exact nativeAverageJacobian_stateRow_limit μ A z n ρ hrow (f n (t-1)) (hf ht) _

end AmpLean
