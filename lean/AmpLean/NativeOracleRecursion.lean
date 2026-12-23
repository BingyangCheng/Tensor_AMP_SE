import AmpLean.NativeStateError

/-! The population-coefficient oracle uses its prescribed covariance in
the actual row update. Its saved covariance therefore also gives the
correct hatted average Jacobian in the comparison with empirical AMP. -/

namespace AmpLean
set_option maxHeartbeats 2200000

section Oracle
variable {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)]

noncomputable def nativeOracleField
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) (n : S) : I n → P n → ℝ :=
  nativeRightMultiply (A n) (Θ t n) + H z.current n -
    nativeRightMultiply (z.previous n) (Ω t n)

noncomputable def nativeOracleStep
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z : NativeAMPState I P) : NativeAMPState I P where
  previous := z.current
  current := fun n => nativeDenoiseArray (f n t) (nativeOracleField Θ Ω A H t z n) (K t n)
  previousField := nativeOracleField Θ Ω A H t z
  previousCovariance := K t

noncomputable def nativeOraclePath
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) :
    ℕ → NativeAMPState I P
  | 0 => nativeAMPInitial X₀
  | t+1 => nativeOracleStep f Θ Ω K A H t (nativeOraclePath f Θ Ω K A X₀ H t)

omit [∀ n, Fintype (I n)] in
theorem nativeOraclePath_initial
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) :
    nativeOraclePath f Θ Ω K A X₀ H 0 = nativeAMPInitial X₀ := rfl

omit [∀ n, Fintype (I n)] in
theorem nativeOraclePath_saved_covariance
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) :
    (nativeOraclePath f Θ Ω K A X₀ H (t+1)).previousCovariance = K t := rfl

theorem nativeOracleStep_jacobian [∀ n, DecidableEq (P n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (w : NativeAMPState I P) (n : S) :
    nativeAMPJacobian f (t+1) (nativeOracleStep f Θ Ω K A H t w) n =
      nativeAverageJacobian (f n t) (nativeOracleField Θ Ω A H t w n) (K t n) := by
  simp [nativeAMPJacobian, nativeOracleStep]

theorem nativeAMPField_oracle_residual [Fintype S] [DecidableEq S]
    [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (w : NativeAMPState I P) (n : S) :
    nativeAMPField C α f A H t w n - nativeOracleField Θ Ω A H t w n =
      nativeRightMultiply (A n)
        (nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (w.current m))-Θ t n) -
      nativeRightMultiply (w.previous n) (nativeAMPReaction C α f t w n-Ω t n) := by
  funext i b
  simp only [nativeAMPField, nativeOracleField, nativeRightMultiply, Pi.sub_apply,
    Pi.add_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem nativeAMPField_oracle_residual_bound [Fintype S] [DecidableEq S]
    [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) →
      EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (A : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (w : NativeAMPState I P) (n : S) :
    normalizedFrobenius (nativeAMPField C α f A H t w n-nativeOracleField Θ Ω A H t w n) ≤
      normalizedFrobenius (A n) *
        ‖nativeModeCovarianceMap C α n (fun m => nativeOverlap (A m) (w.current m))-Θ t n‖ +
      normalizedFrobenius (w.previous n)*‖nativeAMPReaction C α f t w n-Ω t n‖ := by
  rw [nativeAMPField_oracle_residual, sub_eq_add_neg]
  apply (normalizedFrobenius_triangle _ _).trans
  rw [normalizedFrobenius_neg]
  exact add_le_add (normalizedFrobenius_right_multiply _ _)
    (normalizedFrobenius_right_multiply _ _)

theorem nativeOracleField_difference
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (A : NativeArrays I P) (H H' : NativeArrays I P → NativeArrays I P)
    (t : ℕ) (z w : NativeAMPState I P) (n : S) :
    normalizedFrobenius (nativeOracleField Θ Ω A H t z n-nativeOracleField Θ Ω A H' t w n) ≤
      normalizedFrobenius (H z.current n-H' w.current n) +
        normalizedFrobenius (z.previous n-w.previous n)*‖Ω t n‖ := by
  have he : nativeOracleField Θ Ω A H t z n-nativeOracleField Θ Ω A H' t w n =
      (H z.current n-H' w.current n) -
        nativeRightMultiply (z.previous n-w.previous n) (Ω t n) := by
    funext i b
    simp only [nativeOracleField, nativeRightMultiply, Pi.sub_apply, Pi.add_apply,
      sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he, sub_eq_add_neg]
  apply (normalizedFrobenius_triangle _ _).trans
  rw [normalizedFrobenius_neg]
  exact add_le_add_left (normalizedFrobenius_right_multiply _ _) _

end Oracle
end AmpLean
