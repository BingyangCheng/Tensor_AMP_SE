import AmpLean.NativeGaussianFieldBounds

/-! A single Gaussian event controls the actual native field for all
queries. In particular, the query may depend on the whole noise tensor. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 1800000
universe u
section Uniform
variable {M O : Type*} {I₀ : Type u} {I : M → Type u} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [Fintype I₀]
    [∀ m, Fintype (I m)] [∀ m, Fintype (P m)]

noncomputable def nativeGaussianFieldThreshold
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ) : ℝ :=
  nativeFieldDimensionScale (I₀ := I₀) (I := I) ν * nativeCoreL1 C *
    rectangularGaussianThreshold (Fintype.card M + 1) 1 *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))

theorem nativeGaussianFieldThreshold_nonneg
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ) :
    0 ≤ nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν := by
  unfold nativeGaussianFieldThreshold
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (nativeFieldDimensionScale_nonneg _) (nativeCoreL1_nonneg _))
    (rectangularGaussianThreshold_nonneg _ _ (by norm_num))) (Real.sqrt_nonneg _)

theorem nativeGaussianField_uniform_bound [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ)
    (X : (m : M) → I m → P m → ℝ)
    (G : (I₀ × ((m : M) → I m)) → ℝ) (R : ℝ)
    (hX : ∀ m, normalizedFrobenius (X m) ≤ R)
    (hG : ‖nativeTensorForm G‖ ≤ rectangularGaussianThreshold (Fintype.card M + 1) 1 *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) :
    normalizedFrobenius (nativeGaussianField C ν X G) ≤
      nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν * R ^ Fintype.card M := by
  have hc := nativeCoreL1_nonneg C
  have hd := nativeFieldDimensionScale_nonneg (I₀ := I₀) (I := I) ν
  have ht := rectangularGaussianThreshold_nonneg (Fintype.card M + 1) 1 (by norm_num)
  have hp0 : 0 ≤ ∏ m, normalizedFrobenius (X m) :=
    Finset.prod_nonneg (fun m _ => normalizedFrobenius_nonneg (X m))
  have hp : (∏ m, normalizedFrobenius (X m)) ≤ R ^ Fintype.card M := by
    calc
      _ ≤ ∏ _m : M, R := Finset.prod_le_prod
        (fun _ _ => normalizedFrobenius_nonneg _) (fun m _ => hX m)
      _ = _ := by simp
  calc
    _ ≤ nativeFieldDimensionScale (I₀ := I₀) (I := I) ν *
        nativeCoreL1 C * ‖nativeTensorForm G‖ * ∏ m, normalizedFrobenius (X m) :=
      nativeGaussianField_normalized_bound C ν X G
    _ ≤ nativeFieldDimensionScale (I₀ := I₀) (I := I) ν * nativeCoreL1 C *
        (rectangularGaussianThreshold (Fintype.card M + 1) 1 *
          Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) *
        R ^ Fintype.card M := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (mul_nonneg hd hc)) hp hp0
        (mul_nonneg (mul_nonneg hd hc) (mul_nonneg ht (Real.sqrt_nonneg _)))
    _ = _ := by unfold nativeGaussianFieldThreshold; ring

theorem nativeGaussianField_ball_tail [∀ m, Nonempty (I m)]
    (C : O → ((m : M) → P m) → ℝ) (ν R : ℝ) :
    (standardGaussianVector (I₀ × ((m : M) → I m))).real
      {G | ∃ X : (m : M) → I m → P m → ℝ,
        (∀ m, normalizedFrobenius (X m) ≤ R) ∧
        nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν * R ^ Fintype.card M <
          normalizedFrobenius (nativeGaussianField C ν X G)} ≤
      2*Real.exp (-((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) := by
  apply le_trans (measureReal_mono ?_) nativeTensorNorm_tail
  rintro G ⟨X,hX,hbad⟩
  change rectangularGaussianThreshold (Fintype.card M + 1) 1 *
    Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) <
    ‖nativeTensorForm G‖
  by_contra hn
  exact (not_lt_of_ge (nativeGaussianField_uniform_bound C ν X G R hX
    (le_of_not_gt hn))) hbad

theorem nativeGaussianField_adaptive_ball_tail {Ω : Type*} [MeasurableSpace Ω]
    [∀ m, Nonempty (I m)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : O → ((m : M) → P m) → ℝ) (ν R : ℝ)
    (G : Ω → (I₀ × ((m : M) → I m)) → ℝ) (hG : Measurable G)
    (hlaw : μ.map G = standardGaussianVector (I₀ × ((m : M) → I m)))
    (X : Ω → (m : M) → I m → P m → ℝ) :
    μ.real {ω | (∀ m, normalizedFrobenius (X ω m) ≤ R) ∧
      nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν * R ^ Fintype.card M <
        normalizedFrobenius (nativeGaussianField C ν (X ω) (G ω))} ≤
      2*Real.exp (-((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) := by
  let E : Set ((I₀ × ((m : M) → I m)) → ℝ) :=
    {g | rectangularGaussianThreshold (Fintype.card M + 1) 1 *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) <
      ‖nativeTensorForm g‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_nativeTensorNorm
  have hsub : {ω | (∀ m, normalizedFrobenius (X ω m) ≤ R) ∧
      nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν * R ^ Fintype.card M <
        normalizedFrobenius (nativeGaussianField C ν (X ω) (G ω))} ⊆ G ⁻¹' E := by
    rintro ω ⟨hX,hbad⟩
    change rectangularGaussianThreshold (Fintype.card M + 1) 1 *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) <
      ‖nativeTensorForm (G ω)‖
    by_contra hn
    exact (not_lt_of_ge (nativeGaussianField_uniform_bound C ν (X ω) (G ω)
      R hX (le_of_not_gt hn))) hbad
  have hmap : μ.real (G ⁻¹' E) =
      (standardGaussianVector (I₀ × ((m : M) → I m))).real E := by
    rw [← hlaw]
    change (μ (G ⁻¹' E)).toReal = ((μ.map G) E).toReal
    rw [Measure.map_apply hG hE]
  calc
    _ ≤ μ.real (G ⁻¹' E) := measureReal_mono hsub
    _ = _ := hmap
    _ ≤ _ := nativeTensorNorm_tail

omit [DecidableEq M] in
theorem nativeFieldDimensionScale_square (ν : ℝ) (hν : 0 ≤ ν) :
    (nativeFieldDimensionScale (I₀ := I₀) (I := I) ν *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)))^2 =
      (((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) /
        (Fintype.card I₀ : ℝ)) * ((∏ m, (Fintype.card (I m) : ℝ))/ν) := by
  unfold nativeFieldDimensionScale
  simp only [mul_pow, inv_pow, ← Finset.prod_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hν]
  rw [Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv]
  ring

omit [DecidableEq M] in
theorem nativeFieldDimensionScale_bounded (ν : ℝ) (hν : 0 ≤ ν)
    (r a : ℝ)
    (hr : ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) /
      (Fintype.card I₀ : ℝ) ≤ r)
    (ha : (∏ m, (Fintype.card (I m) : ℝ))/ν ≤ a) :
    nativeFieldDimensionScale (I₀ := I₀) (I := I) ν *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) ≤
        Real.sqrt (r*a) := by
  have hratio : 0 ≤ ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) /
      (Fintype.card I₀ : ℝ) := by positivity
  have halpha : 0 ≤ (∏ m, (Fintype.card (I m) : ℝ))/ν := by positivity
  have hr0 : 0 ≤ r := hratio.trans hr
  have ha0 : 0 ≤ a := halpha.trans ha
  have hs := nativeFieldDimensionScale_square (I₀ := I₀) (I := I) ν hν
  have hb := mul_le_mul hr ha halpha hr0
  have htarget := Real.sq_sqrt (mul_nonneg hr0 ha0)
  have hn := nativeFieldDimensionScale_nonneg (I₀ := I₀) (I := I) ν
  nlinarith [Real.sqrt_nonneg (r*a), Real.sqrt_nonneg
    ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))]

theorem nativeGaussianFieldThreshold_bound
    (C : O → ((m : M) → P m) → ℝ) (ν : ℝ) (hν : 0 ≤ ν)
    (r a : ℝ)
    (hr : ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) /
      (Fintype.card I₀ : ℝ) ≤ r)
    (ha : (∏ m, (Fintype.card (I m) : ℝ))/ν ≤ a) :
    nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν ≤
      nativeCoreL1 C * rectangularGaussianThreshold (Fintype.card M + 1) 1 *
        Real.sqrt (r*a) := by
  have h := mul_le_mul_of_nonneg_left
    (nativeFieldDimensionScale_bounded (I₀ := I₀) (I := I) ν hν r a hr ha)
    (mul_nonneg (nativeCoreL1_nonneg C)
      (rectangularGaussianThreshold_nonneg (Fintype.card M + 1) 1 (by norm_num)))
  convert h using 1
  unfold nativeGaussianFieldThreshold
  ring

theorem nativeGaussianField_adaptive_tail {Ω : Type*} [MeasurableSpace Ω]
    [∀ m, Nonempty (I m)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : O → ((m : M) → P m) → ℝ) (ν R : ℝ)
    (G : Ω → (I₀ × ((m : M) → I m)) → ℝ) (hG : Measurable G)
    (hlaw : μ.map G = standardGaussianVector (I₀ × ((m : M) → I m)))
    (X : Ω → (m : M) → I m → P m → ℝ) :
    μ.real {ω | nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν * R ^ Fintype.card M <
      normalizedFrobenius (nativeGaussianField C ν (X ω) (G ω))} ≤
      μ.real {ω | ∃ m, R < normalizedFrobenius (X ω m)} +
        2*Real.exp (-((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) := by
  let A : Set Ω := {ω | ∃ m, R < normalizedFrobenius (X ω m)}
  let B : Set Ω := {ω | nativeGaussianFieldThreshold (I₀ := I₀) (I := I) C ν *
    R ^ Fintype.card M < normalizedFrobenius (nativeGaussianField C ν (X ω) (G ω))}
  have hsub : B ⊆ A ∪ (Aᶜ ∩ B) := by intro ω hω; by_cases h : ω ∈ A <;> simp_all
  have hgood : μ.real (Aᶜ ∩ B) ≤
      2*Real.exp (-((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) := by
    simpa only [A, B, Set.compl_setOf, ← Set.setOf_and, not_exists, not_lt] using
      nativeGaussianField_adaptive_ball_tail μ C ν R G hG hlaw X
  calc
    _ ≤ μ.real (A ∪ (Aᶜ ∩ B)) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real (Aᶜ ∩ B) := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left hgood _

end Uniform

theorem nativeGaussianField_ball_failure_limit {M O : Type*}
    {I₀ : ℕ → Type u} {I : ℕ → M → Type u} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype O] [∀ n, Fintype (I₀ n)]
    [∀ n m, Fintype (I n m)] [∀ n m, Nonempty (I n m)] [∀ m, Fintype (P m)]
    (C : O → ((m : M) → P m) → ℝ) (ν : ℕ → ℝ) (R : ℝ)
    (hdim : Tendsto (fun n => (Fintype.card (I₀ n) : ℝ) +
      ∑ m, (Fintype.card (I n m) : ℝ)) atTop atTop) :
    Tendsto (fun n => (standardGaussianVector (I₀ n × ((m : M) → I n m))).real
      {G | ∃ X : (m : M) → I n m → P m → ℝ,
        (∀ m, normalizedFrobenius (X m) ≤ R) ∧
        nativeGaussianFieldThreshold (I₀ := I₀ n) (I := I n) C (ν n) * R ^ Fintype.card M <
          normalizedFrobenius (nativeGaussianField C (ν n) X G)}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => nativeGaussianField_ball_tail (I₀ := I₀ n) (I := I n) C (ν n) R)
  simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdim).const_mul 2

end AmpLean
