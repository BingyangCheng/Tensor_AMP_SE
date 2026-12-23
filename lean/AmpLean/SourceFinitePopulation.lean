import AmpLean.SourceCausalPopulation

/-! Population consistency restricted to a fixed horizon. No covariance
recursion or coefficient-prefix identity is required after that horizon. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1200000

theorem source_causal_reaction_coefficients_eq_upto {S : Type}
    (j : (t : ℕ) → S → Option (GaussianStackIndex Unit t) →
      GaussianStackIndex Unit t → ℝ) (T : ℕ)
    (hstep : ∀ t < T, ∀ s : S,
      (∀ r k : GaussianStackIndex Unit t,
        j (t + 1) s (some (Sum.inl r)) (Sum.inl k) = j t s (some r) k) ∧
      (∀ r : GaussianStackIndex Unit t,
        j (t + 1) s (some (Sum.inl r)) (Sum.inr ()) = 0) ∧
      (∀ k : GaussianStackIndex Unit t,
        j (t + 1) s (some (Sum.inr ())) (Sum.inl k) = j t s none k) ∧
      j (t + 1) s (some (Sum.inr ())) (Sum.inr ()) = 0) :
    sourceCausalReactionCoefficients (fun t r s => j t s none r) T =
      (fun l r s => j T s l r) := by
  revert hstep
  induction T with
  | zero =>
      intro _
      funext l k s
      exact k.elim
  | succ t ih =>
      intro hstep
      have hi := ih (fun u hu => hstep u (by omega))
      have ht := hstep t (Nat.lt_succ_self t)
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
                    (congrFun (congrFun (congrFun hi (some r)) k) s).trans
                      ((ht s).1 r k).symm
              | inr k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using ((ht s).2.1 r).symm
          | inr r =>
              cases k with
              | inl k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using ((ht s).2.2.1 k).symm
              | inr k =>
                  simpa only [sourceCausalReactionCoefficients,
                    sourcePastReactionCoefficients] using (ht s).2.2.2.symm

section FinitePopulation
variable {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, SFinite (η s)]
    (L : (t : ℕ) → S → Matrix (GaussianStackIndex Unit t) (GaussianStackIndex Unit t) ℝ)
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (hφ : ∀ t s l, Measurable (φ t s l))
    (hprefix : ∀ t s l x,
      φ (t + 1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t + 1)) Sum.inl x))
    (T : ℕ)
    (hrec : ∀ t < T, ∀ s l k, (L (t + 1) s * (L (t + 1) s).transpose)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) l)
        (sourceNewQueryIndex (GaussianStackIndex Unit t) k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (L t) lam (φ t)) s l k)

include hφ hprefix hrec

theorem source_causal_population_covariance_upto :
    ∀ t ≤ T, ∀ s, L t s * (L t s).transpose =
      sourceMomentKernel γ (sourceGaussianQueryOverlap η (L t) lam (φ t)) s := by
  intro t
  induction t with
  | zero =>
      intro _ s
      funext r
      exact r.elim
  | succ t ih =>
      intro ht
      exact source_gaussian_next_covariance_consistent η (L (t + 1)) (L t) lam
        (φ t) (φ (t + 1)) (hφ t) (hprefix t) γ (ih (by omega)) (hrec t (by omega))

theorem source_causal_population_covariance_prefix_upto (t : ℕ) (ht : t < T)
    (s : S) (r u : GaussianStackIndex Unit t) :
    (L (t + 1) s * (L (t + 1) s).transpose) (Sum.inl r) (Sum.inl u) =
      (L t s * (L t s).transpose) r u := by
  calc
    _ = sourceFullMomentKernel γ (sourceGaussianQueryOverlap η (L t) lam (φ t))
        s (some r) (some u) := hrec t ht s (some r) (some u)
    _ = _ := (congrFun (congrFun
      (source_causal_population_covariance_upto η L γ lam φ hφ hprefix T hrec
        t (Nat.le_of_lt ht) s) r) u).symm

theorem source_causal_population_reaction_table_upto
    (dφ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ)
    (hdm : ∀ t s l, Measurable (dφ t s l))
    (hd : ∀ t s l e w, HasFDerivAt
      (fun v => φ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (e,v)))
      (dφ t s l (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (e,w))) w) :
    sourceCausalReactionCoefficients
        (fun t r s => sourceGaussianPopulationReaction η (L t) γ lam (φ t) (dφ t) none r s) T =
      sourceGaussianPopulationReaction η (L T) γ lam (φ T) (dφ T) := by
  apply source_causal_reaction_coefficients_eq_upto
    (fun t s l r => sourceGaussianPopulationReaction η (L t) γ lam (φ t) (dφ t) l r s) T
  intro u hu s
  have hc := source_causal_population_covariance_prefix_upto η L γ lam φ hφ hprefix T hrec u hu
  have hstep := source_gaussian_population_reaction_prefix η (L (u + 1)) (L u) hc lam
    (φ u) (φ (u + 1)) (hφ u) (hprefix u) γ (dφ u) (dφ (u + 1))
    (hdm u) (hd u) (hd (u + 1))
  exact ⟨(fun r k => hstep.1 (some r) k s), (fun r => hstep.2 (some r) s),
    (fun k => hstep.1 none k s), hstep.2 none s⟩

end FinitePopulation
end AmpLean
