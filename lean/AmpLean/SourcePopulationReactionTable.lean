import AmpLean.SourceCausalReactions

/-! The deterministic bookkeeping needed to identify a chronological population
reaction table with the padded lower-triangular table used by the causal
source path.  The derivative/Stein argument supplies the four one-step
prefix identities; this file proves that those identities are exactly enough
to identify every old and new table entry. -/

namespace AmpLean

section PopulationReactionTable

variable {S : Type}

/-- If a time-indexed coefficient table has the four chronological prefix
identities (old-old, old-new, newest-old, and newest-new), then its entries
agree with the padded reaction table generated from its new-query rows. -/
theorem source_causal_reaction_coefficients_eq
    (j : (t : ℕ) → S → Option (GaussianStackIndex Unit t) →
      GaussianStackIndex Unit t → ℝ)
    (hstep : ∀ (t : ℕ) (s : S),
      (∀ r k : GaussianStackIndex Unit t,
        j (t + 1) s (some (Sum.inl r)) (Sum.inl k) = j t s (some r) k) ∧
      (∀ r : GaussianStackIndex Unit t,
        j (t + 1) s (some (Sum.inl r)) (Sum.inr ()) = 0) ∧
      (∀ k : GaussianStackIndex Unit t,
        j (t + 1) s (some (Sum.inr ())) (Sum.inl k) = j t s none k) ∧
      j (t + 1) s (some (Sum.inr ())) (Sum.inr ()) = 0)
    (t : ℕ) :
    sourceCausalReactionCoefficients (fun t r s => j t s none r) t =
      (fun l r s => j t s l r) := by
  induction t with
  | zero =>
      funext l k s
      cases l with
      | none => exact k.elim
      | some r => exact r.elim
  | succ t ih =>
      funext l k s
      cases l with
      | none => rfl
      | some r =>
          cases r with
          | inl r =>
              cases k with
              | inl k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using
                    (congrFun (congrFun (congrFun ih (some r)) k) s).trans
                      ((hstep t s).1 r k).symm
              | inr k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using ((hstep t s).2.1 r).symm
          | inr r =>
              cases k with
              | inl k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using ((hstep t s).2.2.1 k).symm
              | inr k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using (hstep t s).2.2.2.symm

end PopulationReactionTable
end AmpLean
