import Mathlib

/-!
Appendix E. The deterministic comparison bounds iterate and field errors
at a fixed horizon under the localized inequalities. For the AMP paths,
`NativeOracleJointLocalization` controls the localization event and
`NativeOracleConsistency` bounds the oracle coefficient residuals.
-/

namespace AmpLean

/-- Coefficients in a deterministic comparison system for iterate/field errors. -/
def couplingCoeffs (C : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, C)
  | t + 1 =>
      let a := couplingCoeffs C t
      let dn := C * (a.2 + a.1 + 1)
      (dn, C * (dn + a.1 + a.2 + 1))

/-- Shifted nonnegative-time version of the coupled recurrences in (119).
`d 0 = 0`, `e 0 ≤ C*r`, followed by the two coupled recurrences.
There is no assumption that `C < 1`. -/
theorem coupled_error_bound
    (C r : ℝ) (hC : 0 ≤ C)
    (d e : ℕ → ℝ)
    (hd0 : d 0 = 0) (he0 : e 0 ≤ C * r)
    (hd : ∀ t, d (t + 1) ≤ C * (e t + d t + r))
    (he : ∀ t, e (t + 1) ≤ C * (d (t + 1) + d t + e t + r)) :
    ∀ t, d t ≤ (couplingCoeffs C t).1 * r ∧
      e t ≤ (couplingCoeffs C t).2 * r := by
  intro t
  induction t with
  | zero =>
      constructor
      · simp [couplingCoeffs, hd0]
      · simpa [couplingCoeffs] using he0
  | succ t ih =>
      have hdnext :
          d (t + 1) ≤
            (C * ((couplingCoeffs C t).2 + (couplingCoeffs C t).1 + 1)) * r := by
        calc
          d (t + 1) ≤ C * (e t + d t + r) := hd t
          _ ≤ C * ((couplingCoeffs C t).2 * r +
                    (couplingCoeffs C t).1 * r + r) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (add_le_add ih.2 ih.1) r) hC
          _ = _ := by ring
      constructor
      · simpa only [couplingCoeffs] using hdnext
      · calc
          e (t + 1) ≤ C * (d (t + 1) + d t + e t + r) := he t
          _ ≤ C * ((C * ((couplingCoeffs C t).2 +
                          (couplingCoeffs C t).1 + 1)) * r +
                    (couplingCoeffs C t).1 * r +
                    (couplingCoeffs C t).2 * r + r) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (add_le_add (add_le_add hdnext ih.1) ih.2) r) hC
          _ = (couplingCoeffs C (t + 1)).2 * r := by
            simp only [couplingCoeffs]
            ring

/-- Zero remainder and identical initialization force zero discrepancies.
This is a deterministic corollary, not an asymptotic probability theorem. -/
theorem coupled_zero_error
    (C : ℝ) (hC : 0 ≤ C) (d e : ℕ → ℝ)
    (hdnonneg : ∀ t, 0 ≤ d t) (henonneg : ∀ t, 0 ≤ e t)
    (hd0 : d 0 = 0) (he0 : e 0 ≤ 0)
    (hd : ∀ t, d (t + 1) ≤ C * (e t + d t))
    (he : ∀ t, e (t + 1) ≤ C * (d (t + 1) + d t + e t)) :
    ∀ t, d t = 0 ∧ e t = 0 := by
  have h := coupled_error_bound C 0 hC d e hd0
    (by simpa using he0)
    (by simpa using hd)
    (by simpa using he)
  intro t
  have ht := h t
  simp only [mul_zero] at ht
  exact ⟨le_antisymm ht.1 (hdnonneg t), le_antisymm ht.2 (henonneg t)⟩

end AmpLean
