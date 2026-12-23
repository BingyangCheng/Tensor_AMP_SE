import AmpLean.NativeAMPRecursion
import AmpLean.NativeUniformField

/-! One tensor event controls every native mode and all adaptive query
arrays. Output-mode slices are reindexings of the same Gaussian tensor. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 2400000
universe u

section ModeEvent
variable {S : Type*} {I : S → Type u}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (I n)]

def NativeModeTensorGood (G : ((n : S) → I n) → ℝ) : Prop :=
  ∀ n, ‖nativeTensorForm (fun i => G ((Equiv.piSplitAt n I).symm i))‖ ≤
    rectangularGaussianThreshold (Fintype.card {m : S // m ≠ n}+1) 1 *
      Real.sqrt ((Fintype.card (I n) : ℝ) +
        ∑ m : {m : S // m ≠ n}, (Fintype.card (I m) : ℝ))

noncomputable def nativeModeTensorFailureBound : ℝ :=
  ∑ n, 2*Real.exp (-((Fintype.card (I n) : ℝ) +
    ∑ m : {m : S // m ≠ n}, (Fintype.card (I m) : ℝ)))

theorem nativeModeTensorGood_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ((n : S) → I n) → ℝ) (hG : Measurable G)
    (hlaw : μ.map G = standardGaussianVector ((n : S) → I n)) :
    μ.real {ω | ¬ NativeModeTensorGood (G ω)} ≤ nativeModeTensorFailureBound (I := I) := by
  let E := fun n => {ω |
    rectangularGaussianThreshold (Fintype.card {m : S // m ≠ n}+1) 1 *
      Real.sqrt ((Fintype.card (I n) : ℝ) +
        ∑ m : {m : S // m ≠ n}, (Fintype.card (I m) : ℝ)) <
      ‖nativeTensorForm (fun i => G ω ((Equiv.piSplitAt n I).symm i))‖}
  have he : {ω | ¬ NativeModeTensorGood (G ω)} = ⋃ n, E n := by
    ext ω
    simp only [NativeModeTensorGood, Set.mem_setOf_eq, not_forall, not_le, Set.mem_iUnion, E]
  rw [he]
  apply (measureReal_iUnion_fintype_le E).trans
  apply Finset.sum_le_sum
  intro n hn
  let r := fun (g : ((n : S) → I n) → ℝ) i => g ((Equiv.piSplitAt n I).symm i)
  have hr : Measurable r := by fun_prop
  have hs : Measurable (r ∘ G) := hr.comp hG
  have hslaw : μ.map (r ∘ G) =
      standardGaussianVector (I n × ((m : {m : S // m ≠ n}) → I m)) := by
    rw [← Measure.map_map hr hG, hlaw]
    exact standardGaussianVector_reindex (Equiv.piSplitAt n I)
  let B : Set ((I n × ((m : {m : S // m ≠ n}) → I m)) → ℝ) := {g |
    rectangularGaussianThreshold (Fintype.card {m : S // m ≠ n}+1) 1 *
      Real.sqrt ((Fintype.card (I n) : ℝ) +
        ∑ m : {m : S // m ≠ n}, (Fintype.card (I m) : ℝ)) < ‖nativeTensorForm g‖}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const measurable_nativeTensorNorm
  have hm : μ.real (E n) = (standardGaussianVector
      (I n × ((m : {m : S // m ≠ n}) → I m))).real B := by
    rw [← hslaw]
    change (μ _).toReal = ((μ.map (r ∘ G)) B).toReal
    rw [Measure.map_apply hs hB]
    rfl
  rw [hm]
  exact nativeTensorNorm_tail

theorem nativeModeTensorFailureBound_nonneg :
    0 ≤ nativeModeTensorFailureBound (I := I) := by
  unfold nativeModeTensorFailureBound
  positivity

end ModeEvent

theorem nativeModeTensorFailureBound_tendsto
    {S : Type*} {I : ℕ → S → Type u}
    [Fintype S] [DecidableEq S] [∀ k n, Fintype (I k n)]
    (hdim : ∀ n, Tendsto (fun k => (Fintype.card (I k n) : ℝ)) atTop atTop) :
    Tendsto (fun k => nativeModeTensorFailureBound (I := I k)) atTop (𝓝 0) := by
  have ht (n : S) : Tendsto (fun k =>
      2*Real.exp (-((Fintype.card (I k n) : ℝ) +
        ∑ m : {m : S // m ≠ n}, (Fintype.card (I k m) : ℝ)))) atTop (𝓝 0) := by
    have hd := tendsto_atTop_mono (fun k => show (Fintype.card (I k n) : ℝ) ≤
        (Fintype.card (I k n) : ℝ) + ∑ m : {m : S // m ≠ n}, (Fintype.card (I k m) : ℝ) from
      le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))) (hdim n)
    simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd).const_mul 2
  simpa only [nativeModeTensorFailureBound, Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun n _ => ht n)

theorem nativeModeGaussianField_good_bound
    {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (ν Z : ℝ)
    (G : ((n : S) → I n) → ℝ) (hG : NativeModeTensorGood G)
    (hscale : ∀ n, nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤ Z)
    (R : ℝ) (hR : 0 ≤ R) (X : NativeArrays I P)
    (hX : ∀ n, normalizedFrobenius (X n) ≤ R) (n : S) :
    normalizedFrobenius (nativeModeGaussianField C ν G X n) ≤
      Z*R^Fintype.card {m : S // m ≠ n} := by
  exact (nativeGaussianField_uniform_bound (nativeModeCore C n) ν
    (fun m : {m : S // m ≠ n} => X m) _ R (fun m => hX m) (hG n)).trans
    (mul_le_mul_of_nonneg_right (hscale n) (pow_nonneg hR _))

theorem nativeModeFieldThreshold_common_bound
    {S : Type*} {I : S → Type u} {P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (I n)] [∀ n, Fintype (P n)]
    (C : ((n : S) → P n) → ℝ) (ν : ℝ) (hν : 0 ≤ ν) (r a : ℝ)
    (hr : ∀ n, ((Fintype.card (I n) : ℝ) +
      ∑ m : {m : S // m ≠ n}, (Fintype.card (I m) : ℝ))/(Fintype.card (I n) : ℝ) ≤ r)
    (ha : ∀ n, nativeFiniteScale (I := I) ν n ≤ a) (n : S) :
    nativeGaussianFieldThreshold (I₀ := I n)
      (I := fun m : {m : S // m ≠ n} => I m) (nativeModeCore C n) ν ≤
      ∑ m, nativeCoreL1 (nativeModeCore C m) *
        rectangularGaussianThreshold (Fintype.card {k : S // k ≠ m}+1) 1 * Real.sqrt (r*a) := by
  apply (nativeGaussianFieldThreshold_bound (nativeModeCore C n) ν hν r a (hr n) (ha n)).trans
  apply Finset.single_le_sum _ (Finset.mem_univ n)
  intro m hm
  exact mul_nonneg (mul_nonneg (nativeCoreL1_nonneg _)
    (rectangularGaussianThreshold_nonneg _ _ (by norm_num))) (Real.sqrt_nonneg _)

end AmpLean
