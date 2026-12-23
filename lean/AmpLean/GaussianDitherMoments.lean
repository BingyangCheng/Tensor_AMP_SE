import AmpLean.SourcePopulationPSD

/-! Independent Gaussian query dither. The full product law gives the exact
uncentered Gram shift, even when the original queries have nonzero means.
Second moments suffice; no query-Gram nondegeneracy is assumed. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
set_option maxHeartbeats 1200000

section Dither
variable {E J : Type*} [MeasurableSpace E] [Fintype J] [DecidableEq J]
    (μ : Measure E) [IsProbabilityMeasure μ]

omit [DecidableEq J] in
theorem gaussianDither_query_memLp {f : E → ℝ} (hf : MemLp f 2 μ)
    (c : ℝ) (j : J) :
    MemLp (fun z : E × (J → ℝ) => f z.1 + c*z.2 j) 2
      (μ.prod (standardGaussianVector J)) := by
  have hfst : MeasurePreserving (Prod.fst : E × (J → ℝ) → E)
      (μ.prod (standardGaussianVector J)) μ := ⟨measurable_fst, by simp⟩
  have hsnd : MeasurePreserving (Prod.snd : E × (J → ℝ) → J → ℝ)
      (μ.prod (standardGaussianVector J)) (standardGaussianVector J) :=
    ⟨measurable_snd, by simp⟩
  exact (hf.comp_measurePreserving hfst).add
    (((standardGaussian_memLp (standardGaussianVector_marginal j)).comp_measurePreserving hsnd).const_mul c)

theorem gaussianDither_query_product {f h : E → ℝ}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (c : ℝ) (i j : J) :
    (∫ z : E × (J → ℝ), (f z.1+c*z.2 i)*(h z.1+c*z.2 j)
      ∂μ.prod (standardGaussianVector J)) =
      (∫ x, f x*h x ∂μ) + c^2*(if i=j then 1 else 0) := by
  have hfst : MeasurePreserving (Prod.fst : E × (J → ℝ) → E)
      (μ.prod (standardGaussianVector J)) μ := ⟨measurable_fst, by simp⟩
  have hsnd : MeasurePreserving (Prod.snd : E × (J → ℝ) → J → ℝ)
      (μ.prod (standardGaussianVector J)) (standardGaussianVector J) :=
    ⟨measurable_snd, by simp⟩
  have hf' := hf.comp_measurePreserving hfst
  have hh' := hh.comp_measurePreserving hfst
  have hi := (standardGaussian_memLp (standardGaussianVector_marginal i)).comp_measurePreserving hsnd
  have hj := (standardGaussian_memLp (standardGaussianVector_marginal j)).comp_measurePreserving hsnd
  have h0 : Integrable (fun z : E × (J → ℝ) => f z.1*h z.1)
      (μ.prod (standardGaussianVector J)) := hf'.integrable_mul hh'
  have h1 : Integrable (fun z : E × (J → ℝ) => c*(f z.1*z.2 j))
      (μ.prod (standardGaussianVector J)) := (hf'.integrable_mul hj).const_mul c
  have h2 : Integrable (fun z : E × (J → ℝ) => c*(h z.1*z.2 i))
      (μ.prod (standardGaussianVector J)) := (hh'.integrable_mul hi).const_mul c
  have h3 : Integrable (fun z : E × (J → ℝ) => c^2*(z.2 i*z.2 j))
      (μ.prod (standardGaussianVector J)) := (hi.integrable_mul hj).const_mul (c^2)
  have he (z : E × (J → ℝ)) :
      (f z.1+c*z.2 i)*(h z.1+c*z.2 j) =
        ((f z.1*h z.1 + c*(f z.1*z.2 j)) + c*(h z.1*z.2 i)) + c^2*(z.2 i*z.2 j) := by ring
  simp_rw [he]
  have h01 := integral_add h0 h1
  have h012 := integral_add (h0.add h1) h2
  have h0123 := integral_add ((h0.add h1).add h2) h3
  simp only [Pi.add_apply] at h01 h012 h0123
  rw [h0123, h012, h01]
  simp only [integral_const_mul]
  have hb : (∫ z : E × (J → ℝ), f z.1*h z.1 ∂μ.prod (standardGaussianVector J)) =
      ∫ x, f x*h x ∂μ := by
    simpa only [measureReal_univ_eq_one, one_smul] using
      (integral_fun_fst (μ := μ) (ν := standardGaussianVector J) (fun x => f x*h x))
  have hc1 := integral_prod_mul (μ := μ) (ν := standardGaussianVector J) f (fun g => g j)
  have hc2 := integral_prod_mul (μ := μ) (ν := standardGaussianVector J) h (fun g => g i)
  simp only [standardGaussian_mean (standardGaussianVector_marginal _), mul_zero] at hc1 hc2
  have hn : (∫ z : E × (J → ℝ), z.2 i*z.2 j ∂μ.prod (standardGaussianVector J)) =
      if i=j then 1 else 0 := by
    simpa only [measureReal_univ_eq_one, one_smul, standardGaussianVector_cross_moment] using
      (integral_fun_snd (μ := μ) (ν := standardGaussianVector J) (fun g => g i*g j))
  rw [hb, hc1, hc2, hn]
  ring

noncomputable def gaussianDitherGram (f : J → E → ℝ) (c : ℝ) : Matrix J J ℝ :=
  fun i j => ∫ z : E × (J → ℝ), (f i z.1+c*z.2 i)*(f j z.1+c*z.2 j)
    ∂μ.prod (standardGaussianVector J)

theorem gaussianDitherGram_eq (f : J → E → ℝ) (hf : ∀ j, MemLp (f j) 2 μ) (c : ℝ) :
    gaussianDitherGram μ f c = Matrix.of (fun i j => ∫ x, f i x*f j x ∂μ) +
      c^2 • (1 : Matrix J J ℝ) := by
  ext i j
  simpa only [gaussianDitherGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.of_apply] using gaussianDither_query_product μ (hf i) (hf j) c i j

theorem gaussianDitherGram_lower (f : J → E → ℝ) (hf : ∀ j, MemLp (f j) 2 μ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (gaussianDitherGram μ f (Real.sqrt δ) - δ • (1 : Matrix J J ℝ)).PosSemidef := by
  rw [gaussianDitherGram_eq μ f hf, Real.sq_sqrt hδ, add_sub_cancel_right]
  simpa only [one_mul] using weightedIntegralQueryGram_posSemidef μ f
    (fun i j => (hf i).integrable_mul (hf j)) 1 zero_le_one

theorem gaussianDitherGram_posDef (f : J → E → ℝ) (hf : ∀ j, MemLp (f j) 2 μ)
    (δ : ℝ) (hδ : 0 < δ) :
    (gaussianDitherGram μ f (Real.sqrt δ)).PosDef := by
  rw [gaussianDitherGram_eq μ f hf, Real.sq_sqrt hδ.le]
  have hbase : (Matrix.of (fun i j => ∫ x, f i x*f j x ∂μ)).PosSemidef := by
    simpa only [one_mul] using weightedIntegralQueryGram_posSemidef μ f
      (fun i j => (hf i).integrable_mul (hf j)) 1 zero_le_one
  have hnoise : (δ • (1 : Matrix J J ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.posDef_diagonal_iff.mpr (fun _ => hδ)
  exact Matrix.PosDef.posSemidef_add hbase hnoise

end Dither
end AmpLean
