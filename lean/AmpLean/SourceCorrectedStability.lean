import AmpLean.SourceNormalizedBounds
import AmpLean.SourceCausalReactions

/-! Growth and perturbation estimates for the actual source response including
the Onsager correction. The response is identified with the next component of
the existing same-tensor corrected-history construction. -/

namespace AmpLean

noncomputable def sourceCorrectedResponse {Θ D S : Type} [Fintype D] [DecidableEq D]
    {p : ℕ} (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (t : ℕ) (θ : GaussianHistory Θ D t) : D → ℝ :=
  (finiteSingleSourceQuery (f t θ) γ).mulVec G - sourceCausalReaction f σ β t θ

theorem sourceCorrectedResponse_history_update
    {Ω Θ D S : Type} [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ : (Fin p → D) → ℝ) (e : Ω → Θ) (G : Ω → (Fin p → D) → ℝ)
    (t : ℕ) (ω : Ω) :
    let H := gaussianObservedHistory
      (sourceCausalQueries (sourceCausalReactionQueries f σ β) γ) e G
    let Z := fun k => rawToCorrected (sourceCausalReaction f σ β) k (H k ω)
    Z (t+1) = (Z t, sourceCorrectedResponse f σ β γ (G ω) t (Z t)) := by
  rfl

theorem sourceCorrectedResponse_bound
    {Θ D S : Type} [Fintype D] [DecidableEq D] [Nonempty D] {p : ℕ}
    (hp : 0 < p) (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (t : ℕ) (θ : GaussianHistory Θ D t)
    (R L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : ‖sourceNormalizedVector (f t θ)‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => γ w * G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ))
    (hβ : ∀ r s, |β t r s| ≤ B) :
    ‖sourceNormalizedVector (sourceCorrectedResponse f σ β γ G t θ)‖ ≤
      (p : ℝ) * L * R^(p-1) +
        B * ∑ r, ‖sourceNormalizedVector (fun i => sourceHistoryQueries f t θ i r)‖ := by
  unfold sourceCorrectedResponse
  rw [sourceNormalizedVector_sub]
  exact (norm_sub_le _ _).trans (add_le_add
    (finite_source_field_normalized_bound hp (f t θ) γ G R L hL hf hG)
    (sourceNormalizedReaction_bound σ (fun r i => sourceHistoryQueries f t θ i r)
      (β t) B hB hβ))

theorem sourceCorrectedResponse_sub_bound
    {Θ D S : Type} [Fintype D] [DecidableEq D] [Nonempty D] {p : ℕ}
    (hp : 0 < p) (f f' : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ γ' G : (Fin p → D) → ℝ) (t : ℕ) (θ θ' : GaussianHistory Θ D t)
    (R L Ldiff B ρ : ℝ) (hLdiff : 0 ≤ Ldiff) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hf : ‖sourceNormalizedVector (f t θ)‖ ≤ R)
    (hf' : ‖sourceNormalizedVector (f' t θ')‖ ≤ R)
    (hG : ‖orderedTensorForm (fun w => γ w * G w)‖ ≤ L * Real.sqrt (Fintype.card D : ℝ))
    (hGdiff : ‖orderedTensorForm (fun w => (γ w-γ' w) * G w)‖ ≤
      Ldiff * Real.sqrt (Fintype.card D : ℝ))
    (hβ : ∀ r s, |β t r s| ≤ B) (hβdiff : ∀ r s, |β t r s-β' t r s| ≤ ρ) :
    ‖sourceNormalizedVector
      (sourceCorrectedResponse f σ β γ G t θ - sourceCorrectedResponse f' σ β' γ' G t θ')‖ ≤
      ((p : ℝ)^2 * L * (max R 1)^(p-1)) * ‖sourceNormalizedVector (f t θ-f' t θ')‖ +
        (p : ℝ) * Ldiff * R^(p-1) +
        (B * ∑ r, ‖sourceNormalizedVector
            ((fun i => sourceHistoryQueries f t θ i r) - (fun i => sourceHistoryQueries f' t θ' i r))‖ +
          ρ * ∑ r, ‖sourceNormalizedVector (fun i => sourceHistoryQueries f' t θ' i r)‖) := by
  have he : sourceCorrectedResponse f σ β γ G t θ - sourceCorrectedResponse f' σ β' γ' G t θ' =
      ((finiteSingleSourceQuery (f t θ) γ).mulVec G - (finiteSingleSourceQuery (f' t θ') γ').mulVec G) -
        (sourceCausalReaction f σ β t θ - sourceCausalReaction f' σ β' t θ') := by
    unfold sourceCorrectedResponse
    abel
  rw [he, sourceNormalizedVector_sub]
  exact (norm_sub_le _ _).trans (add_le_add
    (finite_source_field_perturbation_bound hp (f t θ) (f' t θ') γ γ' G
      R L Ldiff hLdiff hf hf' hG hGdiff)
    (sourceNormalizedReaction_sub_bound σ (fun r i => sourceHistoryQueries f t θ i r)
      (fun r i => sourceHistoryQueries f' t θ' i r) (β t) (β' t) B ρ hB hρ hβ hβdiff))

end AmpLean
