import AmpLean.NativeOracleRecursion
import AmpLean.EmpiricalWassersteinRows
import AmpLean.PseudoLipschitzMoments

/-! A fixed-dimensional row encoding of a native state and its planted
array. Slots 0, 1, 2 and 3 contain the planted, previous-iterate,
current-iterate and saved-field rows, respectively. -/

open MeasureTheory Filter
open scoped Topology NNReal
namespace AmpLean
set_option maxHeartbeats 2600000

theorem probabilityLimit_pi_dependent {Ω : ℕ → Type*} {R : Type*} {E : R → Type*}
    [Fintype R] [∀ n, MeasurableSpace (Ω n)] [∀ r, PseudoMetricSpace (E r)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → (r : R) → E r) (x : (r : R) → E r)
    (h : ∀ r, ProbabilityLimit μ (fun n ω => X n ω r) (x r)) :
    ProbabilityLimit μ X x := by
  intro ε hε
  have ht : Tendsto (fun n => ∑ r, (μ n).real {ω | ε ≤ dist (X n ω r) (x r)})
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun r _ => h r ε hε)
  apply squeeze_zero (fun _ => measureReal_nonneg) _ ht
  intro n
  apply (measureReal_mono (μ := μ n) (show _ ⊆ ⋃ r, {ω | ε ≤ dist (X n ω r) (x r)} from ?_)).trans
  · exact measureReal_iUnion_fintype_le _
  intro ω hω
  by_contra hn
  have hc : ∀ r, dist (X n ω r) (x r) < ε := by
    simpa only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] using hn
  exact (not_lt.mpr hω) ((dist_pi_lt_iff hε).mpr hc)

theorem probabilityLimit_euclidean_coordinates {Ω : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Ω n)] [Fintype R]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X : (n : ℕ) → Ω n → EuclideanSpace ℝ R) (x : EuclideanSpace ℝ R)
    (h : ∀ r, ProbabilityLimit μ (fun n ω => X n ω r) (x r)) :
    ProbabilityLimit μ X x := by
  have hp := probabilityLimit_pi μ (fun n ω r => X n ω r) (fun r => x r) h
  exact probabilityLimit_continuousAt μ _ _ hp (WithLp.equiv 2 (R → ℝ)).symm
    (PiLp.continuous_equiv_symm 2 (fun _ : R => ℝ)).continuousAt

noncomputable def nativeStateArray {S : Type*} {I P : S → Type*} [∀ n, Fintype (P n)]
    (A : NativeArrays I P) (z : NativeAMPState I P) (n : S) (r : Fin 4) : I n → P n → ℝ :=
  if r = 0 then A n else if r = 1 then z.previous n else if r = 2 then z.current n else z.previousField n

noncomputable def nativeStateRow {S : Type*} {I P : S → Type*} [∀ n, Fintype (P n)]
    (A : NativeArrays I P) (z : NativeAMPState I P) (n : S) (i : I n) :
    EuclideanSpace ℝ (Fin 4 × P n) :=
  matrixEuclidean (fun r p => nativeStateArray A z n r i p)

noncomputable def nativeStateBlock {P : Type*} [Fintype P] (r : Fin 4) :
    EuclideanSpace ℝ (Fin 4 × P) →L[ℝ] EuclideanSpace ℝ P :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (P → ℝ)).symm (fun p => x (r,p))
      map_add' := by intro x y; ext p; rfl
      map_smul' := by intro a x; ext p; rfl }

theorem nativeStateBlock_apply {P : Type*} [Fintype P] (r : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4 × P)) (p : P) :
    nativeStateBlock r x p = x (r,p) := rfl

theorem nativeStateBlock_row {S : Type*} {I P : S → Type*} [∀ n, Fintype (P n)]
    (A : NativeArrays I P) (z : NativeAMPState I P) (n : S) (i : I n) (r : Fin 4) :
    nativeStateBlock r (nativeStateRow A z n i) = nativeRow (nativeStateArray A z n r) i := by
  ext p
  rfl

noncomputable def nativeStateMoment {P : Type*} [Fintype P]
    (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P))) (r s : Fin 4) :
    EuclideanSpace ℝ (P × P) :=
  matrixEuclidean (fun a b => ∫ x, x (r,a)*x (s,b) ∂ρ)

theorem nativeStateOverlap_probability_limit
    {Ω : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k n, Fintype (I k n)] [∀ n, Fintype (P n)]
    (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Ω k → NativeArrays (I k) P)
    (z : (k : ℕ) → Ω k → NativeAMPState (I k) P)
    (n : S) (ρ : Measure (EuclideanSpace ℝ (Fin 4 × P n)))
    (hrow : PseudoLipschitzTwoRowLimit μ (fun k ω i => nativeStateRow (A k ω) (z k ω) n i) ρ)
    (r s : Fin 4) :
    ProbabilityLimit μ (fun k ω => nativeOverlap (nativeStateArray (A k ω) (z k ω) n r)
      (nativeStateArray (A k ω) (z k ω) n s)) (nativeStateMoment ρ r s) := by
  apply probabilityLimit_euclidean_coordinates
  intro ab
  exact hrow (fun x => x (r,ab.1)*x (s,ab.2)) 1
    (pseudoLipschitzTwo_coordinate_product (r,ab.1) (s,ab.2))

end AmpLean
