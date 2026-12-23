import AmpLean.CoreCovarianceMap
import AmpLean.ProbabilityProducts

/-! Bounded-set stability and probability limits for the concrete general-core
matrix coefficients. Coefficient convergence here is deduced from joint
input convergence; the actual AMP input convergence is a separate task. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 2400000

section Core
variable {M O : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [∀ m, Fintype (P m)]

theorem coreCovarianceMap_partial_apply (C : O → ((m : M) → P m) → ℝ)
    (α : ℝ) (E : (m : M) → EuclideanSpace ℝ (P m × P m))
    (m : M) (H : EuclideanSpace ℝ (P m × P m)) (a b : O) :
    (coreCovarianceMap C α).toContinuousLinearMap E m H (a,b) =
      α * ∑ p, ∑ q, C a p * C b q * H (p m,q m) *
        ∏ k ∈ Finset.univ.erase m, E k (p k,q k) := by
  change coreCovarianceMap C α (Function.update E m H) (a,b) = _
  rw [coreCovarianceMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have he : (∏ k, Function.update E m H k (p k,q k)) =
      H (p m,q m) * ∏ k ∈ Finset.univ.erase m, E k (p k,q k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [he]
  ring

theorem coreReactionMap_apply (C : O → ((m : M) → P m) → ℝ) (α : ℝ)
    (Q J : (m : M) → EuclideanSpace ℝ (P m × P m)) (a b : O) :
    coreReactionMap C α Q J (a,b) = ∑ m,
      α * ∑ p, ∑ q, C a p * C b q * J m (p m,q m) *
        ∏ k ∈ Finset.univ.erase m, Q k (p k,q k) := by
  change (EuclideanSpace.proj (a,b)) (∑ m,
    (coreCovarianceMap C α).toContinuousLinearMap Q m (J m)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun m _ => coreCovarianceMap_partial_apply C α Q m (J m) a b)

theorem coreReactionMap_local_bound (C : O → ((m : M) → P m) → ℝ)
    (α A R : ℝ) (hα : |α| ≤ A) (hR : 0 ≤ R)
    (Q J Q' J' : (m : M) → EuclideanSpace ℝ (P m × P m))
    (hQ : ∀ m, ‖Q m‖ ≤ R) (hJ : ∀ m, ‖J m‖ ≤ R)
    (hQ' : ∀ m, ‖Q' m‖ ≤ R) (hJ' : ∀ m, ‖J' m‖ ≤ R) :
    ‖coreReactionMap C α Q J - coreReactionMap C α Q' J'‖ ≤
      (Fintype.card M : ℝ) *
        (A * ‖coreCovarianceMap C 1‖ * Fintype.card M * R^(Fintype.card M-1)) *
        (‖Q-Q'‖ + ‖J-J'‖) := by
  let L := A * ‖coreCovarianceMap C 1‖ * Fintype.card M * R^(Fintype.card M-1)
  have hA : 0 ≤ A := (abs_nonneg α).trans hα
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hu (U V : (m : M) → EuclideanSpace ℝ (P m × P m))
      (hU : ∀ k, ‖U k‖ ≤ R) (hV : ∀ k, ‖V k‖ ≤ R) (m k : M) :
      ‖Function.update U m (V m) k‖ ≤ R := by
    by_cases hk : k=m
    · subst k; simpa only [Function.update_self] using hV m
    · simpa only [Function.update_of_ne hk] using hU k
  have hd (m : M) :
      ‖Function.update Q m (J m) - Function.update Q' m (J' m)‖ ≤
        ‖Q-Q'‖ + ‖J-J'‖ := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro k
    by_cases hk : k=m
    · subst k
      simp only [Pi.sub_apply, Function.update_self]
      exact (norm_le_pi_norm (J-J') m).trans (by linarith [norm_nonneg (Q-Q')])
    · simp only [Pi.sub_apply, Function.update_of_ne hk]
      exact (norm_le_pi_norm (Q-Q') k).trans (by linarith [norm_nonneg (J-J')])
  have hb (m : M) :
      ‖(coreCovarianceMap C α).toContinuousLinearMap Q m (J m) -
        (coreCovarianceMap C α).toContinuousLinearMap Q' m (J' m)‖ ≤
        L * (‖Q-Q'‖+‖J-J'‖) :=
    (coreCovarianceMap_local_bound C α A R hα hR _ _
      (hu Q J hQ hJ m) (hu Q' J' hQ' hJ' m)).trans
      (mul_le_mul_of_nonneg_left (hd m) hL)
  calc
    _ = ‖∑ m, ((coreCovarianceMap C α).toContinuousLinearMap Q m (J m) -
        (coreCovarianceMap C α).toContinuousLinearMap Q' m (J' m))‖ := by
      rw [Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ m, ‖(coreCovarianceMap C α).toContinuousLinearMap Q m (J m) -
        (coreCovarianceMap C α).toContinuousLinearMap Q' m (J' m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m : M, L * (‖Q-Q'‖+‖J-J'‖) := Finset.sum_le_sum (fun m _ => hb m)
    _ = _ := by simp [L, mul_assoc]

theorem continuous_coreCovarianceMap (C : O → ((m : M) → P m) → ℝ) :
    Continuous (fun z : ℝ × ((m : M) → EuclideanSpace ℝ (P m × P m)) =>
      coreCovarianceMap C z.1 z.2) := by
  have he : (fun z : ℝ × ((m : M) → EuclideanSpace ℝ (P m × P m)) =>
      coreCovarianceMap C z.1 z.2) =
      (fun z => z.1 • coreCovarianceMap C 1 z.2) := by
    funext z
    rw [coreCovarianceMap_scale C z.1, ContinuousMultilinearMap.smul_apply]
  rw [he]
  exact continuous_fst.smul ((coreCovarianceMap C 1).cont.comp continuous_snd)

attribute [local irreducible] coreCovarianceMap coreReactionMap

theorem continuous_coreReactionMap (C : O → ((m : M) → P m) → ℝ) :
    Continuous (fun z : ℝ × (((m : M) → EuclideanSpace ℝ (P m × P m)) ×
      ((m : M) → EuclideanSpace ℝ (P m × P m))) =>
      coreReactionMap C z.1 z.2.1 z.2.2) := by
  simp only [coreReactionMap, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  apply continuous_finset_sum
  intro m hm
  exact (continuous_coreCovarianceMap C).comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).update m
      ((continuous_apply m).comp (continuous_snd.comp continuous_snd))))

theorem coreCovarianceMap_probability_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (C : O → ((m : M) → P m) → ℝ)
    (α : (n : ℕ) → Ω n → ℝ) (α₀ : ℝ)
    (E : (n : ℕ) → Ω n → (m : M) → EuclideanSpace ℝ (P m × P m))
    (E₀ : (m : M) → EuclideanSpace ℝ (P m × P m))
    (hα : ProbabilityLimit μ α α₀) (hE : ProbabilityLimit μ E E₀) :
    ProbabilityLimit μ (fun n ω => coreCovarianceMap C (α n ω) (E n ω))
      (coreCovarianceMap C α₀ E₀) := by
  exact probabilityLimit_continuousAt μ
    (fun n ω => (α n ω,E n ω)) (α₀,E₀) (probabilityLimit_prod μ α E α₀ E₀ hα hE)
    (fun z : ℝ × ((m : M) → EuclideanSpace ℝ (P m × P m)) =>
      coreCovarianceMap C z.1 z.2) (continuous_coreCovarianceMap C).continuousAt

theorem coreReactionMap_probability_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (C : O → ((m : M) → P m) → ℝ)
    (α : (n : ℕ) → Ω n → ℝ) (α₀ : ℝ)
    (Q J : (n : ℕ) → Ω n → (m : M) → EuclideanSpace ℝ (P m × P m))
    (Q₀ J₀ : (m : M) → EuclideanSpace ℝ (P m × P m))
    (hα : ProbabilityLimit μ α α₀) (hQ : ProbabilityLimit μ Q Q₀)
    (hJ : ProbabilityLimit μ J J₀) :
    ProbabilityLimit μ (fun n ω => coreReactionMap C (α n ω) (Q n ω) (J n ω))
      (coreReactionMap C α₀ Q₀ J₀) := by
  exact probabilityLimit_continuousAt μ
    (fun n ω => (α n ω,(Q n ω,J n ω))) (α₀,(Q₀,J₀))
    (probabilityLimit_prod μ α (fun n ω => (Q n ω,J n ω)) α₀ (Q₀,J₀) hα
      (probabilityLimit_prod μ Q J Q₀ J₀ hQ hJ))
    (fun z : ℝ × (((m : M) → EuclideanSpace ℝ (P m × P m)) ×
      ((m : M) → EuclideanSpace ℝ (P m × P m))) =>
      coreReactionMap C z.1 z.2.1 z.2.2) (continuous_coreReactionMap C).continuousAt

end Core
end AmpLean
