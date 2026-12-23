import AmpLean.GaussianCovariateStein

/-! Population identities for Gaussian integration by parts cover covariance
realization, inverse-covariance cancellation, unused history coordinates
and transfer from the independent product law. `SourceOnsagerAlgebra`
expresses the finite-rank term through moments. `SourceGaussianPL2Comparison`
combines moment convergence with the Stein identity. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AmpLean

section History
variable {E R : Type*} [MeasurableSpace E] [Fintype R] [DecidableEq R]
variable (η : Measure E) [IsProbabilityMeasure η]

/-- The history Stein identity for a prescribed PSD covariance, realized by
its principal square root. Singular covariances are allowed. -/
theorem gaussian_history_stein (K : Matrix R R ℝ) (hK : K.PosSemidef)
    (φ : E → (R → ℝ) → ℝ) (dφ : E → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hm : Measurable (fun z : E × (R → ℝ) => φ z.1 z.2))
    (hdm : Measurable (fun z : E × (R → ℝ) => dφ z.1 z.2))
    (hd : ∀ e w, HasFDerivAt (φ e) (dφ e w) w)
    (hb : ∀ e w, ‖dφ e w‖₊ ≤ C) (hzero : MemLp (fun e => φ e 0) 2 η) (r : R) :
    ∫ z : E × (R → ℝ), hK.sqrt.mulVec z.2 r * φ z.1 (hK.sqrt.mulVec z.2)
        ∂η.prod (standardGaussianVector R) =
      ∑ s, K r s *
        ∫ z : E × (R → ℝ), dφ z.1 (hK.sqrt.mulVec z.2) (Pi.single s 1)
          ∂η.prod (standardGaussianVector R) := by
  have ht : hK.sqrt.transpose = hK.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hK.posSemidef_sqrt.isHermitian
  simpa only [ht, hK.sqrt_mul_self] using
    gaussian_covariate_stein_bounded_derivative η hK.sqrt φ dφ hm hdm hd hb hzero r

/-- The population equality in the source Stein step: inverse covariance
times query/history cross moments equals the expected history gradient. -/
theorem gaussian_history_stein_regression (K : Matrix R R ℝ) (hK : K.PosDef)
    (φ : E → (R → ℝ) → ℝ) (dφ : E → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hm : Measurable (fun z : E × (R → ℝ) => φ z.1 z.2))
    (hdm : Measurable (fun z : E × (R → ℝ) => dφ z.1 z.2))
    (hd : ∀ e w, HasFDerivAt (φ e) (dφ e w) w)
    (hb : ∀ e w, ‖dφ e w‖₊ ≤ C) (hzero : MemLp (fun e => φ e 0) 2 η) :
    K⁻¹.mulVec (fun r => ∫ z : E × (R → ℝ),
      hK.posSemidef.sqrt.mulVec z.2 r * φ z.1 (hK.posSemidef.sqrt.mulVec z.2)
        ∂η.prod (standardGaussianVector R)) =
      fun r => ∫ z : E × (R → ℝ), dφ z.1 (hK.posSemidef.sqrt.mulVec z.2) (Pi.single r 1)
        ∂η.prod (standardGaussianVector R) := by
  have he := funext (gaussian_history_stein η K hK.posSemidef φ dφ hm hdm hd hb hzero)
  rw [he]
  change K⁻¹.mulVec (K.mulVec _) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), Matrix.one_mulVec]

end History

/-- If a query reads only selected history coordinates, its derivative in
any unused coordinate vanishes. In particular this applies to future times. -/
theorem gaussian_history_unused_derivative {R S : Type*} [Fintype R] [DecidableEq R]
    (κ : S → R) (f : (S → ℝ) → ℝ)
    (df : (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ w, HasFDerivAt (fun v : R → ℝ => f (v ∘ κ)) (df w) w)
    (i : R) (hi : ∀ s, κ s ≠ i) (w : R → ℝ) : df w (Pi.single i 1) = 0 := by
  have hd' : HasFDerivAt (fun v : R → ℝ => f (v ∘ κ)) (df w)
      (Function.update w i (w i)) := by simpa using hd w
  have h := hd'.comp_hasDerivAt (w i) (hasDerivAt_update w i (w i))
  change HasDerivAt (fun x => f (Function.update w i x ∘ κ))
    (df w (Pi.single i 1)) (w i) at h
  have he : (fun x => f (Function.update w i x ∘ κ)) = fun _ : ℝ => f (w ∘ κ) := by
    funext x
    congr 1
    funext s
    exact Function.update_of_ne (hi s) _ _
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

/-- Transfer the product-law identity to measurable random covariates and
a standard Gaussian vector on any probability space, assuming their independence. -/
theorem gaussian_independent_covariate_stein {Ω E D R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → E) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (L : Matrix R D ℝ) (φ : E → (R → ℝ) → ℝ)
    (dφ : E → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ a w, HasFDerivAt (φ a) (dφ a w) w)
    (hf : MemLp (fun z : E × (D → ℝ) => φ z.1 (L.mulVec z.2)) 2
      ((μ.map e).prod (standardGaussianVector D)))
    (hdf : ∀ s, Integrable
      (fun z : E × (D → ℝ) => dφ z.1 (L.mulVec z.2) (Pi.single s 1))
      ((μ.map e).prod (standardGaussianVector D))) (r : R) :
    ∫ ω, L.mulVec (G ω) r * φ (e ω) (L.mulVec (G ω)) ∂μ =
      ∑ s, (L * L.transpose) r s *
        ∫ ω, dφ (e ω) (L.mulVec (G ω)) (Pi.single s 1) ∂μ := by
  letI : IsProbabilityMeasure (μ.map e) := isProbabilityMeasure_map he.aemeasurable
  have hj : μ.map (fun ω => (e ω, G ω)) = (μ.map e).prod (standardGaussianVector D) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hG.aemeasurable).mp hind
    simpa only [hnoise] using h
  have transport (k : E × (D → ℝ) → ℝ)
      (hk : Integrable k ((μ.map e).prod (standardGaussianVector D))) :
      ∫ ω, k (e ω, G ω) ∂μ = ∫ z, k z ∂(μ.map e).prod (standardGaussianVector D) := by
    have hkm : AEStronglyMeasurable k (μ.map (fun ω => (e ω, G ω))) :=
      hj.symm ▸ hk.aestronglyMeasurable
    have h := integral_map (he.prodMk hG).aemeasurable hkm
    rw [hj] at h
    exact h.symm
  have hpsnd : MeasurePreserving (Prod.snd : E × (D → ℝ) → D → ℝ)
      ((μ.map e).prod (standardGaussianVector D)) (standardGaussianVector D) :=
    ⟨measurable_snd, by simp⟩
  have hint := ((standardGaussianVector_matrix_memLp L r).comp_measurePreserving hpsnd).integrable_mul hf
  have ht := transport (fun z : E × (D → ℝ) => L.mulVec z.2 r * φ z.1 (L.mulVec z.2)) hint
  dsimp only at ht
  rw [ht, gaussian_covariate_stein (μ.map e) L φ dφ hd hf hdf r]
  apply Finset.sum_congr rfl
  intro s _
  have ht' := transport (fun z : E × (D → ℝ) => dφ z.1 (L.mulVec z.2) (Pi.single s 1)) (hdf s)
  dsimp only at ht'
  rw [ht']

end AmpLean
