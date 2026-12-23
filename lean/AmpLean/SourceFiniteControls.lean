import AmpLean.SourceStaticTightness
import AmpLean.SourceDitherComparison

/-! Finite-species, finite-horizon row-map and reaction controls. The row-map
constants are uniform for dither parameters in [0,1]. Finite reaction-table
convergence supplies both the coefficient error and eventual uniform bounds. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem sourceNormalizedVector_uniform_bound {D : Type*} [Fintype D] [Nonempty D]
    (f : D → ℝ) (Z : ℝ) (hZ : 0 ≤ Z) (hf : ∀ i, |f i| ≤ Z) :
    ‖sourceNormalizedVector f‖ ≤ Z := by
  apply (sq_le_sq₀ (norm_nonneg _) hZ).mp
  rw [sourceNormalizedVector_norm_sq]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹*∑ _i : D, Z^2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro i hi
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hZ).mpr (hf i)
    _ = Z^2 := by simp [Fintype.card_ne_zero]

theorem sourceDitherStaticNorm_column_bound {Θ D S K : Type} {C : S → Type*}
    [Fintype D] [Fintype K] [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (e0 : Θ) (z : D → K → ℝ) (k : K) :
    ‖sourceNormalizedVector (fun i => z i k)‖ ≤
      ‖sourceNormalizedVector (fun i =>
        ‖euclideanStaticCoordinates (C (σ i) ⊕ K) (joinDitherCovariates (e (σ i) e0 i,z i))‖)‖ := by
  have h := sourceNormalizedVector_pointwise_bound (fun i => z i k)
    (fun i => ‖euclideanStaticCoordinates (C (σ i) ⊕ K)
      (joinDitherCovariates (e (σ i) e0 i,z i))‖) 1 zero_le_one (fun i => by
        simp only [one_mul, abs_of_nonneg (norm_nonneg _)]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le
          (euclideanStaticCoordinates (C (σ i) ⊕ K)
            (joinDitherCovariates (e (σ i) e0 i,z i))) (Sum.inr k))
  simpa only [one_mul] using h

theorem sourceFixedDitherMaps_uniform_controls {S : Type} {C : S → Type*}
    [Fintype S] [∀ s, Fintype (C s)]
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (A : (t : ℕ) → S → ℝ≥0)
    (hφ : ∀ t < T, ∀ s, LipschitzWith (A t s) (φ t s none)) :
    ∃ K : ℝ≥0, ∃ Z : ℝ, 0 ≤ Z ∧
      ∀ δ, 0 ≤ δ → δ ≤ 1 → ∀ t < T, ∀ s,
        LipschitzWith K (sourceFixedDitherMaps φ T δ t s none) ∧
        |sourceFixedDitherMaps φ T δ t s none 0| ≤ Z := by
  classical
  let c := fun (t : Fin T) s => A t.val s *
    ‖euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit t.val)‖₊
  let K : ℝ≥0 := (∑ t : Fin T, ∑ s, c t s)+1
  let Z := ∑ t : Fin T, ∑ s, |φ t.val s none 0|
  refine ⟨K,Z,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)),?_⟩
  intro δ hδ hδ1 t ht s
  have hc : c ⟨t,ht⟩ s ≤ ∑ u : Fin T, ∑ v, c u v :=
    (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (f := fun u : Fin T => ∑ v, c u v)
        (fun _ _ => zero_le _) (Finset.mem_univ (⟨t,ht⟩ : Fin T)))
  have hd : ‖Real.sqrt δ‖₊ ≤ (1 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), NNReal.coe_one]
      using Real.sqrt_le_one.mpr hδ1
  constructor
  · apply (sourceDitherRowMap_lipschitz (hφ t ht s) (Real.sqrt δ) (sourceDitherTime T t none)).weaken
    exact add_le_add hc hd
  · have hz : |φ t s none 0| ≤ Z :=
      (Finset.single_le_sum (f := fun s => |φ t s none 0|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s)).trans
        (Finset.single_le_sum (f := fun u : Fin T => ∑ s, |φ u.val s none 0|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
          (Finset.mem_univ (⟨t,ht⟩ : Fin T)))
    simpa only [sourceFixedDitherMaps, sourceDitherRowMap, map_zero,
      PiLp.zero_apply, mul_zero, add_zero] using hz

noncomputable def sourceReactionTableNorm {S : Type} [Fintype S]
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ) (T : ℕ) : ℝ :=
  ‖fun t : Fin T => β t.val‖

theorem sourceReactionTableNorm_bound {S : Type} [Fintype S]
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ) (T t : ℕ) (ht : t < T)
    (r : GaussianStackIndex Unit t) (s : S) :
    |β t r s| ≤ sourceReactionTableNorm β T := by
  change ‖β t r s‖ ≤ _
  exact (norm_le_pi_norm (β t r) s).trans
    ((norm_le_pi_norm (β t) r).trans (norm_le_pi_norm (fun t : Fin T => β t.val) ⟨t,ht⟩))

theorem sourceReactionTableNorm_tendsto_zero {S : Type} [Fintype S]
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (βseq : ℕ → (t : ℕ) → GaussianStackIndex Unit t → S → ℝ) (T : ℕ)
    (hβ : ∀ t < T, Tendsto (βseq · t) atTop (𝓝 (β t))) :
    Tendsto (fun k => sourceReactionTableNorm (fun t r s => β t r s-βseq k t r s) T)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun k (t : Fin T) => βseq k t.val) atTop
      (𝓝 (fun t : Fin T => β t.val)) := tendsto_pi_nhds.mpr (fun t => hβ t.val t.isLt)
  have h := ((tendsto_const_nhds (x := fun t : Fin T => β t.val)).sub ht).norm
  simpa only [sub_self, norm_zero, sourceReactionTableNorm, Pi.sub_def] using h

theorem sourceReactionTable_eventually_uniform {S : Type} [Fintype S]
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (βseq : ℕ → (t : ℕ) → GaussianStackIndex Unit t → S → ℝ) (T : ℕ)
    (hβ : ∀ t < T, Tendsto (βseq · t) atTop (𝓝 (β t))) :
    ∃ B ≥ 0, (∀ t < T, ∀ r s, |β t r s| ≤ B) ∧
      ∀ᶠ k in atTop, ∀ t < T, ∀ r s, |βseq k t r s| ≤ B := by
  refine ⟨sourceReactionTableNorm β T+1, by unfold sourceReactionTableNorm; positivity,
    fun t ht r s => (sourceReactionTableNorm_bound β T t ht r s).trans (by linarith),?_⟩
  have he := (sourceReactionTableNorm_tendsto_zero β βseq T hβ).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he] with k hk
  intro t ht r s
  have hd := sourceReactionTableNorm_bound (fun t r s => β t r s-βseq k t r s) T t ht r s
  have hb := sourceReactionTableNorm_bound β T t ht r s
  have h := abs_sub_le (βseq k t r s) (β t r s) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at h
  linarith

end AmpLean
