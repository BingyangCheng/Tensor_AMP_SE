import AmpLean.GaussianModel

/-!
Exact conditional Gaussian laws for fixed deterministic observation matrices.
The proof identifies the full joint distribution using scalar projections,
constructs a Markov kernel, and verifies its disintegration identity.

The final theorem applies this kernel to the normalized ordered-tensor response.
Its inverse exists by the original D.3 query-Gram and amplitude hypotheses.
This is not the causal adaptive-conditioning theorem: substituting a random
history-dependent matrix into a fixed-matrix a.e. identity is not justified here.
-/

open MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace AmpLean

/-- A finite-coordinate matrix response is measurable. -/
theorem measurable_matrix_mulVec {D R : Type*} [Fintype D]
    (A : Matrix R D ℝ) : Measurable A.mulVec :=
  measurable_pi_lambda _ fun _ =>
    (continuous_const.matrix_dotProduct continuous_id).measurable

/-- Finite Borel measures on coordinate arrays are determined by all real linear projections. -/
theorem finite_measure_eq_of_linear_projections {D : Type*} [Fintype D]
    {μ ν : Measure (D → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : D → ℝ, μ.map (fun x => dotProduct x a) =
      ν.map (fun x => dotProduct x a)) : μ = ν := by
  classical
  let L : (D → ℝ) →ₗ[ℝ] (D → ℝ) →ₗ[ℝ] ℝ :=
    Matrix.toLinearMap₂' ℝ (1 : Matrix D D ℝ)
  have hL (x y : D → ℝ) : L x y = dotProduct x y := by
    simp [L, Matrix.toLinearMap₂'_apply']
  have hsep : ∀ x ≠ 0, L x ≠ 0 := by
    intro x hx
    apply DFunLike.ne_iff.mpr
    refine ⟨x, ?_⟩
    change L x x ≠ 0
    rw [hL]
    exact ne_of_gt (coordInner_self_pos x hx)
  have hc : Continuous (fun p : (D → ℝ) × (D → ℝ) => L p.1 p.2) := by
    simp_rw [hL]
    exact continuous_fst.matrix_dotProduct continuous_snd
  apply ext_of_integral_char_eq continuous_probChar probChar_ne_one hsep hc
  intro a
  have he := congrArg (fun ρ : Measure ℝ =>
    ∫ z, (probChar z : ℂ) ∂ρ) (h a)
  dsimp only at he
  have hm : Measurable (fun x : D → ℝ => dotProduct x a) := by fun_prop
  rw [integral_map hm.aemeasurable
    (show Measurable (fun z : ℝ => (probChar z : ℂ)) from by
      simpa only [probChar_apply] using (by fun_prop : Measurable
        (fun z : ℝ => Complex.exp (z * Complex.I)))).aestronglyMeasurable,
    integral_map hm.aemeasurable
    (show Measurable (fun z : ℝ => (probChar z : ℂ)) from by
      simpa only [probChar_apply] using (by fun_prop : Measurable
        (fun z : ℝ => Complex.exp (z * Complex.I)))).aestronglyMeasurable] at he
  simpa only [BoundedContinuousFunction.char_apply, hL] using he

/-- The variance of a projected linear response is the covariance quadratic form. -/
theorem matrix_transpose_energy {D R : Type*} [Fintype D] [Fintype R]
    (A : Matrix R D ℝ) (a : R → ℝ) :
    (∑ i, (A.transpose.mulVec a i)^2) =
      dotProduct a ((A * A.transpose).mulVec a) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, pow_two]

/-- Centered Gaussian linear images with equal covariance have equal full laws, including singular cases. -/
theorem gaussian_linear_image_eq_of_covariance_eq {D E R : Type*}
    [Fintype D] [Fintype E] [Fintype R]
    (A : Matrix R D ℝ) (B : Matrix R E ℝ)
    (h : A * A.transpose = B * B.transpose) :
    (standardGaussianVector D).map A.mulVec =
      (standardGaussianVector E).map B.mulVec := by
  classical
  apply finite_measure_eq_of_linear_projections
  intro a
  have hA (g : D → ℝ) : dotProduct (A.mulVec g) a =
      dotProduct (A.transpose.mulVec a) g := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hB (g : E → ℝ) : dotProduct (B.mulVec g) a =
      dotProduct (B.transpose.mulVec a) g := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hm : Measurable (fun x : R → ℝ => dotProduct x a) := by fun_prop
  rw [Measure.map_map hm
      (measurable_matrix_mulVec A),
    Measure.map_map hm
      (measurable_matrix_mulVec B)]
  change (standardGaussianVector D).map (fun x => dotProduct (A.mulVec x) a) =
    (standardGaussianVector E).map (fun x => dotProduct (B.mulVec x) a)
  simp_rw [hA, hB]
  change (standardGaussianVector D).map (fun x => ∑ i, A.transpose.mulVec a i * x i) =
    (standardGaussianVector E).map (fun x => ∑ i, B.transpose.mulVec a i * x i)
  rw [standardGaussianVector_linear_law, standardGaussianVector_linear_law]
  congr 2
  rw [matrix_transpose_energy, matrix_transpose_energy, h]

/-- The original observation/vector pair and its independent-noise reconstruction have the same covariance. -/
theorem gaussian_observation_joint_covariance {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) (H : Matrix D R ℝ)
    (hAH : A * H = 1) (hP : (H * A).transpose = H * A) :
    (Matrix.fromRows A 1) * (Matrix.fromRows A 1).transpose =
      (Matrix.fromBlocks A 0 (H * A) (1 - H * A)) *
        (Matrix.fromBlocks A 0 (H * A) (1 - H * A)).transpose := by
  have hAP : A * (H * A) = A := by rw [← Matrix.mul_assoc, hAH, Matrix.one_mul]
  have hPP : (H * A) * (H * A) = H * A := by
    rw [Matrix.mul_assoc H A (H * A), hAP]
  have hPA : (H * A) * A.transpose = A.transpose := by
    have ht := congrArg Matrix.transpose hAP
    simpa [Matrix.transpose_mul, hP] using ht
  have hres : (H * A) * (H * A) + (1 - H * A) * (1 - H * A) = 1 := by
    noncomm_ring [hPP]
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_sub, hP,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.one_mul,
    hAP, hPA, hres]

/-- Gaussian regression mean plus an independent projected standard Gaussian vector. -/
noncomputable def gaussianObservationKernel {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D]
    (H : Matrix D R ℝ) (P : Matrix D D ℝ) : Kernel (R → ℝ) (D → ℝ) :=
  ((Kernel.id : Kernel (R → ℝ) (R → ℝ)).prod
    (Kernel.const (R → ℝ) (standardGaussianVector D))).map
    (fun yg => H.mulVec yg.1 + (1 - P).mulVec yg.2)

instance {D R : Type*} [Fintype D] [Fintype R] [DecidableEq D]
    (H : Matrix D R ℝ) (P : Matrix D D ℝ) :
    IsMarkovKernel (gaussianObservationKernel H P) := by
  unfold gaussianObservationKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The explicit affine Gaussian law at each observation value. -/
theorem gaussianObservationKernel_apply {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D]
    (H : Matrix D R ℝ) (P : Matrix D D ℝ) (y : R → ℝ) :
    gaussianObservationKernel H P y = (standardGaussianVector D).map
      (fun g => H.mulVec y + (1 - P).mulVec g) := by
  unfold gaussianObservationKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop)
      measurable_prodMk_left]
  rfl

/-- The proposed conditional kernel is the affine pushforward of independent observation and noise. -/
theorem gaussianObservationKernel_compProd {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D]
    (H : Matrix D R ℝ) (P : Matrix D D ℝ)
    (μ : Measure (R → ℝ)) [IsFiniteMeasure μ] :
    μ ⊗ₘ gaussianObservationKernel H P =
      (μ.prod (standardGaussianVector D)).map
        (fun yg => (yg.1, H.mulVec yg.1 + (1 - P).mulVec yg.2)) := by
  ext s hs
  have hf : Measurable (fun yg : (R → ℝ) × (D → ℝ) =>
      (yg.1, H.mulVec yg.1 + (1 - P).mulVec yg.2)) := by fun_prop
  rw [Measure.compProd_apply hs, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro y
  rw [gaussianObservationKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- The joint distribution of (A G, G) equals the composition product with the explicit kernel. -/
theorem gaussian_observation_joint_law {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) (H : Matrix D R ℝ)
    (hAH : A * H = 1) (hP : (H * A).transpose = H * A) :
    (standardGaussianVector D).map (fun g => (A.mulVec g, g)) =
      ((standardGaussianVector D).map A.mulVec) ⊗ₘ
        gaussianObservationKernel H (H * A) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : R ⊕ D => ℝ)
  let eG := MeasurableEquiv.sumPiEquivProdPi (fun _ : D ⊕ D => ℝ)
  have he := congrArg (fun μ : Measure (R ⊕ D → ℝ) => μ.map e)
    (gaussian_linear_image_eq_of_covariance_eq (Matrix.fromRows A 1)
      (Matrix.fromBlocks A 0 (H * A) (1 - H * A))
      (gaussian_observation_joint_covariance A H hAH hP))
  dsimp only at he
  rw [Measure.map_map e.measurable (measurable_matrix_mulVec _),
    Measure.map_map e.measurable (measurable_matrix_mulVec _)] at he
  have hg : (standardGaussianVector (D ⊕ D)).map eG =
      (standardGaussianVector D).prod (standardGaussianVector D) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : D ⊕ D => gaussianReal 0 1)).map_eq
  have hm : Measurable (fun gg : (D → ℝ) × (D → ℝ) =>
      (A.mulVec gg.1, H.mulVec (A.mulVec gg.1) + (1 - H * A).mulVec gg.2)) := by
    fun_prop
  have hr : (standardGaussianVector (D ⊕ D)).map
      (e ∘ (Matrix.fromBlocks A 0 (H * A) (1 - H * A)).mulVec) =
      ((standardGaussianVector D).prod (standardGaussianVector D)).map
        (fun gg => (A.mulVec gg.1,
          H.mulVec (A.mulVec gg.1) + (1 - H * A).mulVec gg.2)) := by
    rw [← hg, Measure.map_map hm eG.measurable]
    congr 1
    ext g <;>
    simp [Function.comp_def, e, eG, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, Matrix.fromBlocks_mulVec, Matrix.mulVec_mulVec]
  have hl : (e ∘ (Matrix.fromRows A 1).mulVec) =
      (fun g : D → ℝ => (A.mulVec g, g)) := by
    ext g <;>
    simp [Function.comp_def, e, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, Matrix.fromRows_mulVec]
  rw [hl, hr] at he
  rw [he, gaussianObservationKernel_compProd]
  have hp := Measure.map_prod_map (standardGaussianVector D) (standardGaussianVector D)
    (measurable_matrix_mulVec A) measurable_id
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (by fun_prop) ((measurable_matrix_mulVec A).prodMap measurable_id)]
  rfl

/-- The disintegration identity identifies the actual regular conditional law, not merely its moments. -/
theorem gaussian_observation_condDistrib {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) (H : Matrix D R ℝ)
    (hAH : A * H = 1) (hP : (H * A).transpose = H * A) :
    ∀ᵐ y ∂(standardGaussianVector D).map A.mulVec,
      condDistrib id A.mulVec (standardGaussianVector D) y =
        (standardGaussianVector D).map
          (fun g => H.mulVec y + (1 - H * A).mulVec g) := by
  have hh := condDistrib_ae_eq_of_measure_eq_compProd (measurable_matrix_mulVec A)
    measurable_id (gaussianObservationKernel H (H * A))
    (gaussian_observation_joint_law A H hAH hP)
  filter_upwards [hh] with y hy
  rw [← hy, gaussianObservationKernel_apply]

/-- Invertibility of the response covariance gives the Gaussian regression right inverse. -/
theorem gaussian_regression_right_inverse {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) (hM : IsUnit (A * A.transpose)) :
    A * (A.transpose * (A * A.transpose)⁻¹) = 1 := by
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)

/-- The Gaussian regression projection is symmetric. -/
theorem gaussian_regression_projection_symmetric {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) :
    (A.transpose * (A * A.transpose)⁻¹ * A).transpose =
      A.transpose * (A * A.transpose)⁻¹ * A := by
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Exact Gaussian conditioning on a fixed full-row-rank linear observation. -/
theorem gaussian_linear_conditioning {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (A : Matrix R D ℝ) (hM : IsUnit (A * A.transpose)) :
    ∀ᵐ y ∂(standardGaussianVector D).map A.mulVec,
      condDistrib id A.mulVec (standardGaussianVector D) y =
        (standardGaussianVector D).map (fun g =>
          (A.transpose * (A * A.transpose)⁻¹).mulVec y +
          (1 - A.transpose * (A * A.transpose)⁻¹ * A).mulVec g) :=
  gaussian_observation_condDistrib A (A.transpose * (A * A.transpose)⁻¹)
    (gaussian_regression_right_inverse A hM) (gaussian_regression_projection_symmetric A)

/-- A positive Loewner lower bound implies positive definiteness. -/
theorem matrix_posDef_of_positive_lower_bound {R : Type*}
    [Fintype R] [DecidableEq R] (M : Matrix R R ℝ) (c : ℝ) (hc : 0 < c)
    (hM : (M - c • 1).PosSemidef) : M.PosDef := by
  have hI : (c • (1 : Matrix R R ℝ)).PosDef := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    apply Matrix.PosDef.diagonal
    intro i
    simpa using hc
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hM hI

/-- D.3 gives invertibility of the actual finite-system response covariance under its original hypotheses. -/
theorem finiteSourceResponseCovariance_posDef {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] [Nonempty D]
    {p : ℕ} (hp : 3 ≤ p) (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) :
    (finiteSourceResponseCovariance F γ).PosDef := by
  apply matrix_posDef_of_positive_lower_bound _
    ((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) / (max 1 (Real.sqrt b))^2)
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  · exact (finiteSourceResponseCovariance_d3_operator_bounds hp F a b ha hab
      hFL hFU γ γmin γmax hmin hγ).1

/-- The fixed-query conditioning formula for the actual normalized tensor-response matrix. No adaptive-query claim is made. -/
theorem finiteSourceResponse_fixed_conditioning {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] [Nonempty D]
    {p : ℕ} (hp : 3 ≤ p) (F : Matrix D R ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose * F) - a • (1 : Matrix R R ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix R R ℝ) - (Fintype.card D : ℝ)⁻¹ • (F.transpose * F)).PosSemidef)
    (γ : (Fin p → D) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ i, γmin ≤ γ i ∧ γ i ≤ γmax) :
    ∀ᵐ y ∂(standardGaussianVector (Fin p → D)).map (finiteSourceResponseMatrix F γ).mulVec,
      condDistrib id (finiteSourceResponseMatrix F γ).mulVec
          (standardGaussianVector (Fin p → D)) y =
        (standardGaussianVector (Fin p → D)).map (fun g =>
          ((finiteSourceResponseMatrix F γ).transpose *
            (finiteSourceResponseCovariance F γ)⁻¹).mulVec y +
          (1 - (finiteSourceResponseMatrix F γ).transpose *
            (finiteSourceResponseCovariance F γ)⁻¹ * finiteSourceResponseMatrix F γ).mulVec g) := by
  exact gaussian_linear_conditioning (finiteSourceResponseMatrix F γ)
    (finiteSourceResponseCovariance_posDef hp F a b ha hab hFL hFU γ γmin γmax hmin hγ).isUnit

end AmpLean
