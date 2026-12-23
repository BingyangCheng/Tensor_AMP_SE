import AmpLean.SourceProjectedRows
import AmpLean.LipschitzRowTransport

/-! The actual stored query history is a Lipschitz readout of the static
and corrected-field row. At horizon T, only query regularity at times
strictly below T is used; no new map at time T is evaluated. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

noncomputable def euclideanHistoryRestrictCLM (C R T : Type*)
    [Fintype C] [Fintype R] [Fintype T] (ι : R → T) :
    EuclideanSpace ℝ (C ⊕ T) →L[ℝ] EuclideanSpace ℝ (C ⊕ R) :=
  LinearMap.toContinuousLinearMap
    { toFun := euclideanHistoryRestrict C R T ι
      map_add' := by intro x y; ext u; cases u <;> rfl
      map_smul' := by intro a x; ext u; cases u <;> rfl }

theorem lipschitz_euclideanHistoryRestrict (C R T : Type*)
    [Fintype C] [Fintype R] [Fintype T] (ι : R → T) :
    LipschitzWith ‖euclideanHistoryRestrictCLM C R T ι‖₊
      (euclideanHistoryRestrict C R T ι) :=
  (euclideanHistoryRestrictCLM C R T ι).lipschitz

theorem lipschitz_finite_coordinates {E R : Type*}
    [PseudoMetricSpace E] [Fintype R]
    (g : E → R → ℝ) (K : R → ℝ≥0)
    (hg : ∀ r, LipschitzWith (K r) (fun x => g x r)) :
    LipschitzWith (∑ r, K r) g := by
  classical
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro r
  exact ((hg r).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.single_le_sum (fun j _ => (K j).coe_nonneg)
        (Finset.mem_univ r) : (K r : ℝ) ≤ ∑ j, (K j : ℝ))) dist_nonneg)

section Queries
variable {S : Type} {C : S → Type*} [∀ s, Fintype (C s)]
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)

noncomputable def sourceJointQueryReadout (T : ℕ) (s : S)
    (x : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T)) :=
  (x, fun r : GaussianStackIndex Unit T => φ T s (some r) x)

theorem sourceJointQueryReadout_lipschitz
    (hprefix : ∀ t s l x,
      φ (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x))
    (T : ℕ) (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l)) (s : S) :
    ∃ K, LipschitzWith K (sourceJointQueryReadout φ T s) := by
  classical
  have hcoord : ∀ r : GaussianStackIndex Unit T,
      ∃ K, LipschitzWith K (fun x => φ T s (some r) x) := by
    cases T with
    | zero => intro r; exact r.elim
    | succ t =>
      intro r
      let l := (sourceNewQueryIndex (GaussianStackIndex Unit t)).symm r
      let P := euclideanHistoryRestrictCLM (C s) (GaussianStackIndex Unit t)
        (GaussianStackIndex Unit (t+1)) Sum.inl
      have heq : (fun x => φ (t+1) s (some r) x) = (fun x => φ t s l (P x)) := by
        funext x
        simpa only [l, Equiv.apply_symm_apply] using hprefix t s l x
      refine ⟨A t s l * ‖P‖₊, ?_⟩
      rw [heq]
      exact (hφ t (Nat.lt_succ_self t) s l).comp P.lipschitz
  choose K hK using hcoord
  have hqueries := lipschitz_finite_coordinates (fun x r => φ T s (some r) x) K hK
  exact ⟨max 1 (∑ r, K r), LipschitzWith.id.prodMk hqueries⟩

theorem sourcePathRow_joint_queries_eq {Θ D : Type} [Fintype D] [DecidableEq D] {p : ℕ}
    (erow : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (hprefix : ∀ t s l x,
      φ (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
        φ t s l (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x))
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e0 : Θ) (T : ℕ) (s : S) (i : {i : D // σ i = s}) :
    (sourcePathRow erow σ φ β γ G e0 T s i,
      sourceHistoryQueries (sourceRowQueries erow σ φ) T
        (sourceCorrectedPath (sourceRowQueries erow σ φ) σ β γ G e0 T) i) =
    sourceJointQueryReadout φ T s (sourcePathRow erow σ φ β γ G e0 T s i) := by
  rcases i with ⟨i,rfl⟩
  apply Prod.ext
  · rfl
  · funext r
    exact source_history_queries_row_representation erow σ φ hprefix T
      (sourceCorrectedPath (sourceRowQueries erow σ φ) σ β γ G e0 T) i r

end Queries
end AmpLean
