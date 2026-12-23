import Mathlib

/-!
Deterministic algebra underlying Appendix D, equations (83)–(84), and the
inverse restriction used in the conditional-covariance calculation.

These are conditional algebraic results, NOT a proof of Gaussian conditioning,
Stein's identity, invertibility of the actual AMP operator, or state evolution.
-/

namespace AmpLean

/-- The normal-equation residual identity, in a possibly noncommutative ring.
`Minv * M = 1` and `D * Dinv = 1` are explicit prerequisites. -/
theorem normal_equation_residual
    {R : Type*} [Ring R]
    (M D B Minv Dinv W O : R)
    (hM : M = D + B)
    (hMinv : Minv * M = 1)
    (hDinv : D * Dinv = 1) :
    Minv * (W + O) - Dinv * W =
      Minv * (O - B * (Dinv * W)) := by
  have h : Minv * W + Minv * (B * (Dinv * W)) = Dinv * W := by
    calc
      Minv * W + Minv * (B * (Dinv * W)) =
          Minv * (D * (Dinv * W)) + Minv * (B * (Dinv * W)) := by
            rw [← mul_assoc D Dinv W, hDinv, one_mul]
      _ = Minv * ((D + B) * (Dinv * W)) := by
            rw [add_mul, mul_add]
      _ = Minv * (M * (Dinv * W)) := by rw [hM]
      _ = Dinv * W := by rw [← mul_assoc, hMinv, one_mul]
  calc
    Minv * (W + O) - Dinv * W =
        Minv * W + Minv * O - Dinv * W := by rw [mul_add]
    _ = Minv * O - Minv * (B * (Dinv * W)) := by
      conv_lhs => rw [← h]
      abel
    _ = Minv * (O - B * (Dinv * W)) := by rw [mul_sub]

/-- The same residual identity on the actual vector space of stacked responses,
not just in a square-matrix ring. -/
theorem normal_equation_vector
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M D B Minv Dinv : V →ₗ[ℝ] V) (W O : V)
    (hM : ∀ v, M v = D v + B v)
    (hMinv : ∀ v, Minv (M v) = v)
    (hDinv : ∀ v, D (Dinv v) = v) :
    Minv (W + O) - Dinv W = Minv (O - B (Dinv W)) := by
  have h : Minv W + Minv (B (Dinv W)) = Dinv W := by
    calc
      Minv W + Minv (B (Dinv W)) =
          Minv (D (Dinv W) + B (Dinv W)) := by rw [map_add, hDinv]
      _ = Minv (M (Dinv W)) := by rw [hM]
      _ = Dinv W := hMinv (Dinv W)
  calc
    Minv (W + O) - Dinv W = Minv W + Minv O - Dinv W := by rw [map_add]
    _ = Minv O - Minv (B (Dinv W)) := by
      conv_lhs => rw [← h]
      abel
    _ = Minv (O - B (Dinv W)) := by rw [map_sub]

/-- The norm estimate once the actual inverse and residual have been identified. -/
theorem normal_equation_norm_bound
    {R : Type*} [NormedRing R]
    (M D B Minv Dinv W O : R)
    (hM : M = D + B)
    (hMinv : Minv * M = 1)
    (hDinv : D * Dinv = 1) :
    ‖Minv * (W + O) - Dinv * W‖ ≤
      ‖Minv‖ * ‖O - B * (Dinv * W)‖ := by
  rw [normal_equation_residual M D B Minv Dinv W O hM hMinv hDinv]
  exact norm_mul_le _ _

/-- Equality of inverses on an invariant set. In the paper, `S` is the
old-query orthogonal complement. This lemma does not prove its invariance. -/
theorem inverse_agrees_on_invariant_set
    {V : Type*} (M D Minv Dinv : V → V) (S : Set V)
    (hMinv : Function.LeftInverse Minv M)
    (hDinv : Function.RightInverse Dinv D)
    (hpres : ∀ x ∈ S, Dinv x ∈ S)
    (hagree : ∀ x ∈ S, M x = D x)
    {x : V} (hx : x ∈ S) :
    Minv x = Dinv x := by
  calc
    Minv x = Minv (D (Dinv x)) := by rw [hDinv x]
    _ = Minv (M (Dinv x)) := by rw [hagree (Dinv x) (hpres x hx)]
    _ = Dinv x := hMinv (Dinv x)

/-- The first matrix identity in the Gaussian calculation, equation (147).
It does not require the precision and covariance matrices to commute. -/
theorem gaussian_overlap_algebra
    {R : Type*} [Ring R] (L K Linv Sinv : R)
    (hL : Linv * L = 1) (hS : (K + L) * Sinv = 1) :
    Linv * K * Sinv = Linv - Sinv := by
  have h : Linv * K * Sinv + Sinv = Linv := by
    calc
      Linv * K * Sinv + Sinv = Linv * (K + L) * Sinv := by
        rw [mul_add, add_mul, hL, one_mul]
      _ = Linv * ((K + L) * Sinv) := mul_assoc _ _ _
      _ = Linv := by rw [hS, mul_one]
  exact eq_sub_of_add_eq h

end AmpLean
