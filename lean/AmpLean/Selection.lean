import Mathlib

/-!
The deterministic positive-margin step in Appendix F, equation (130).
Probability convergence, finite-union bounds, and conditional independence are
not included. Stating the margin as a hypothesis is intentional and explicit.
-/

namespace AmpLean

/-- Uniform score accuracy smaller than half the separation preserves the
unique population minimizer. A finite family is needed to obtain a positive
gap from uniqueness, not for this deterministic implication itself. -/
theorem strict_order_of_uniform_error
    {J : Type*} (L Lhat : J → ℝ) (star : J) (eps gap : ℝ)
    (herror : ∀ j, |Lhat j - L j| ≤ eps)
    (hgap : ∀ j, j ≠ star → gap ≤ L j - L star)
    (hsmall : 2 * eps < gap) :
    ∀ j, j ≠ star → Lhat star < Lhat j := by
  intro j hj
  have hjlo := (abs_le.mp (herror j)).1
  have hstarhi := (abs_le.mp (herror star)).2
  have hsep := hgap j hj
  linarith

/-- Every empirical minimizer agrees with `star` on the good-score event. -/
theorem empirical_minimizer_eq_of_uniform_error
    {J : Type*} (L Lhat : J → ℝ) (star chosen : J) (eps gap : ℝ)
    (herror : ∀ j, |Lhat j - L j| ≤ eps)
    (hgap : ∀ j, j ≠ star → gap ≤ L j - L star)
    (hsmall : 2 * eps < gap)
    (hmin : ∀ j, Lhat chosen ≤ Lhat j) :
    chosen = star := by
  by_contra hne
  have hlt := strict_order_of_uniform_error L Lhat star eps gap
    herror hgap hsmall chosen hne
  exact (not_lt_of_ge (hmin star)) hlt

end AmpLean
