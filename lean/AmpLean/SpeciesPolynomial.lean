import Mathlib

/-! The source covariance polynomial and its first and second coordinate
derivatives, expressed in species-weighted overlap variables. -/

namespace AmpLean
section SpeciesPolynomial
variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def speciesCovariancePolynomial {p : ℕ}
    (γ : (Fin p → S) → ℝ) (x : S → ℝ) : ℝ :=
  ∑ τ : Fin p → S, (γ τ)^2 * ∏ a : Fin p, x (τ a)

noncomputable def speciesCovarianceGradient {p : ℕ}
    (γ : (Fin p → S) → ℝ) (x : S → ℝ) (s : S) : ℝ :=
  ∑ τ : Fin p → S, (γ τ)^2 * ∑ k : Fin p,
    (if τ k = s then 1 else 0) * ∏ a ∈ Finset.univ.erase k, x (τ a)

noncomputable def speciesCovarianceHessian {p : ℕ}
    (γ : (Fin p → S) → ℝ) (x : S → ℝ) (s v : S) : ℝ :=
  ∑ τ : Fin p → S, (γ τ)^2 * ∑ k : Fin p, ∑ l ∈ Finset.univ.erase k,
    (if τ k = s then 1 else 0) * (if τ l = v then 1 else 0) *
      ∏ a ∈ (Finset.univ.erase k).erase l, x (τ a)

theorem speciesCovariancePolynomial_derivative {p : ℕ}
    (γ : (Fin p → S) → ℝ) (x : S → ℝ) (s : S) :
    HasDerivAt
      (fun t : ℝ => speciesCovariancePolynomial γ (fun v => x v + t * (if v = s then 1 else 0)))
      (speciesCovarianceGradient γ x s) 0 := by
  unfold speciesCovariancePolynomial speciesCovarianceGradient
  apply HasDerivAt.sum
  intro τ hτ
  apply HasDerivAt.const_mul
  have h (a : Fin p) : HasDerivAt
      (fun t : ℝ => x (τ a) + t * (if τ a = s then 1 else 0))
      (if τ a = s then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if τ a = s then 1 else 0)).const_add (x (τ a))
  simpa only [zero_mul, add_zero, smul_eq_mul, mul_comm] using
    HasDerivAt.finset_prod (u := Finset.univ) (fun a ha => h a)

theorem speciesCovarianceGradient_derivative {p : ℕ}
    (γ : (Fin p → S) → ℝ) (x : S → ℝ) (s v : S) :
    HasDerivAt
      (fun t : ℝ => speciesCovarianceGradient γ (fun w => x w + t * (if w = v then 1 else 0)) s)
      (speciesCovarianceHessian γ x s v) 0 := by
  unfold speciesCovarianceGradient speciesCovarianceHessian
  apply HasDerivAt.sum
  intro τ hτ
  apply HasDerivAt.const_mul
  apply HasDerivAt.sum
  intro k hk
  have h (a : Fin p) : HasDerivAt
      (fun t : ℝ => x (τ a) + t * (if τ a = v then 1 else 0))
      (if τ a = v then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if τ a = v then 1 else 0)).const_add (x (τ a))
  simpa only [zero_mul, add_zero, Finset.mul_sum, smul_eq_mul,
    mul_assoc, mul_comm, mul_left_comm] using
    (HasDerivAt.finset_prod (u := Finset.univ.erase k) (fun a ha => h a)).const_mul
      (if τ k = s then 1 else 0)

end SpeciesPolynomial
end AmpLean
