import AmpLean.SourceUniformField

/-! A single Gaussian event controls every amplitude table on a fixed finite
label set. Taking labels to be species words gives uniformity over fill
parameters while retaining the same original tensor sample. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean

def labelTensorGood {D J : Type*} [Fintype D] [DecidableEq J] {p : ℕ}
    (κ : (Fin p → D) → J) (L : ℝ) : Set ((Fin p → D) → ℝ) :=
  {G | ∀ j, ‖orderedTensorForm (fun w => (if κ w = j then (1 : ℝ) else 0) * G w)‖ ≤
    L * Real.sqrt (Fintype.card D : ℝ)}

theorem orderedTensorForm_label_decomposition
    {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J] {p : ℕ}
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ) :
    orderedTensorForm (fun w => γ (κ w) * G w) =
      ∑ j, γ j • orderedTensorForm (fun w => (if κ w = j then (1 : ℝ) else 0) * G w) := by
  ext q
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    orderedTensorForm_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simp [eq_comm, mul_assoc]

theorem orderedTensorForm_label_bound
    {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J] {p : ℕ}
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (L a : ℝ) (ha : 0 ≤ a) (hγ : ∀ j, |γ j| ≤ a)
    (hgood : G ∈ labelTensorGood κ L) :
    ‖orderedTensorForm (fun w => γ (κ w) * G w)‖ ≤
      ((Fintype.card J : ℝ) * a * L) * Real.sqrt (Fintype.card D : ℝ) := by
  rw [orderedTensorForm_label_decomposition]
  calc
    _ ≤ ∑ j, ‖γ j • orderedTensorForm
        (fun w => (if κ w = j then (1 : ℝ) else 0) * G w)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, a * (L * Real.sqrt (Fintype.card D : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (ContinuousMultilinearMap.opNorm_smul_le (γ j) _).trans
      rw [Real.norm_eq_abs]
      exact mul_le_mul (hγ j) (hgood j) (norm_nonneg _) ha
    _ = _ := by simp; ring

theorem measurableSet_labelTensorGood
    {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J] {p : ℕ}
    (κ : (Fin p → D) → J) (L : ℝ) : MeasurableSet (labelTensorGood κ L) := by
  have he : labelTensorGood κ L = ⋂ j : J,
      {G | ‖orderedTensorForm (fun w => (if κ w = j then (1 : ℝ) else 0) * G w)‖ ≤
        L * Real.sqrt (Fintype.card D : ℝ)} := by ext G; simp [labelTensorGood]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_le
    (measurable_gaussianTensorNorm (fun w => if κ w=j then 1 else 0)) measurable_const)

theorem gaussian_labelTensorGood_tail
    {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J] {p : ℕ}
    (κ : (Fin p → D) → J) :
    (standardGaussianVector (Fin p → D)).real (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ ≤
      (Fintype.card J : ℝ) * (2 * Real.exp (-(Fintype.card D : ℝ))) := by
  have he : (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ = ⋃ j : J,
      {G | gaussianTensorThreshold p 1 * Real.sqrt (Fintype.card D : ℝ) <
        ‖orderedTensorForm (fun w => (if κ w = j then (1 : ℝ) else 0) * G w)‖} := by
    ext G
    simp only [labelTensorGood, Set.mem_compl_iff, Set.mem_setOf_eq,
      not_forall, not_le, Set.mem_iUnion]
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _j : J, 2 * Real.exp (-(Fintype.card D : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [gaussianTensorThreshold, neg_mul, one_mul] using
        gaussian_tensor_norm_sqrt_dim_tail (fun w => if κ w=j then (1 : ℝ) else 0)
          1 (by norm_num) (fun w => by dsimp; split_ifs <;> norm_num) 1 (by norm_num)
    _ = _ := by simp

/-- The same event may be used for arbitrary adaptive queries and all
amplitude tables simultaneously. No independence from those queries is used. -/
theorem gaussian_labelTensorGood_pullback_tail
    {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype J] [DecidableEq J] {p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : (Fin p → D) → J) (G : Ω → (Fin p → D) → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector (Fin p → D)) :
    μ.real (G ⁻¹' (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ) ≤
      (Fintype.card J : ℝ) * (2 * Real.exp (-(Fintype.card D : ℝ))) := by
  have hm : μ.real (G ⁻¹' (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ) =
      (standardGaussianVector (Fin p → D)).real (labelTensorGood κ (gaussianTensorThreshold p 1))ᶜ := by
    rw [← hnoise]
    change (μ _).toReal = ((μ.map G) _).toReal
    rw [Measure.map_apply hG (measurableSet_labelTensorGood κ _).compl]
  rw [hm]
  exact gaussian_labelTensorGood_tail κ

theorem gaussian_labelTensorGood_failure_limit
    {Ω D : ℕ → Type*} {J : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)] [Fintype J] [DecidableEq J] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (κ : (n : ℕ) → (Fin p → D n) → J)
    (G : (n : ℕ) → Ω n → (Fin p → D n) → ℝ) (hG : ∀ n, Measurable (G n))
    (hnoise : ∀ n, (μ n).map (G n) = standardGaussianVector (Fin p → D n))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    Tendsto (fun n => (μ n).real
      (G n ⁻¹' (labelTensorGood (κ n) (gaussianTensorThreshold p 1))ᶜ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => gaussian_labelTensorGood_pullback_tail (μ n) (κ n) (G n) (hG n) (hnoise n))
  simpa only [mul_zero] using
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2).const_mul (Fintype.card J : ℝ)

end AmpLean
