import AmpLean.GaussianConditioning

/-!
Measurable Gaussian kernels and an exact one-step causal conditioning rule.
A history parameter controls both the current affine Gaussian law and the next
linear query. The innovation covariance need be invertible only almost surely
under the history law; the current Gaussian residual factor may be singular.

The final result transports the update to any probability space carrying the
stated conditional-Gaussian joint law. Independent external covariates provide
the initial joint law. `GaussianHistory` iterates this step and
`GaussianHistoryStack` identifies the posterior with stacked regression.
`SourceGramStack` verifies the innovation condition for the source queries.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace AmpLean

instance matrixMeasurableSpace {D R S : Type*} [MeasurableSpace S] :
    MeasurableSpace (Matrix R D S) := inferInstanceAs (MeasurableSpace (R → D → S))

instance finiteRealMatrixBorelSpace {D R : Type*} [Fintype D] [Fintype R] :
    BorelSpace (Matrix R D ℝ) := inferInstanceAs (BorelSpace (R → D → ℝ))

instance finiteRealMatrixSecondCountable {D R : Type*} [Fintype D] [Fintype R] :
    SecondCountableTopology (Matrix R D ℝ) :=
  inferInstanceAs (SecondCountableTopology (R → D → ℝ))

/-- The total real matrix inverse is Borel measurable, including its definition at singular matrices. -/
theorem measurable_matrix_inverse {Θ R : Type*} [MeasurableSpace Θ]
    [Fintype R] [DecidableEq R] (A : Θ → Matrix R R ℝ) (hA : Measurable A) :
    Measurable (fun θ => (A θ)⁻¹) := by
  have h : Measurable (fun M : Matrix R R ℝ => M⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact h.comp hA

/-- Measurability of a product of rectangular matrix-valued maps. -/
theorem measurable_matrix_product {Θ D R S : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [Fintype S]
    (A : Θ → Matrix R D ℝ) (B : Θ → Matrix D S ℝ)
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun θ => A θ * B θ) :=
  (continuous_fst.matrix_mul continuous_snd).measurable.comp (hA.prodMk hB)

/-- A history-dependent matrix applied to a history-dependent vector is measurable. -/
theorem measurable_varying_matrix_mulVec {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R]
    (A : Θ → Matrix R D ℝ) (x : Θ → D → ℝ)
    (hA : Measurable A) (hx : Measurable x) :
    Measurable (fun θ => (A θ).mulVec (x θ)) :=
  (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (hA.prodMk hx)

/-- Transposition preserves measurability of finite matrix arrays. -/
theorem measurable_matrix_transpose {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] (A : Θ → Matrix R D ℝ) (hA : Measurable A) :
    Measurable (fun θ => (A θ).transpose) :=
  continuous_id.matrix_transpose.measurable.comp hA

/-- The Gaussian regression right inverse of a fixed observation matrix. -/
noncomputable def gaussianRegression {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq R]
    (A : Matrix R D ℝ) : Matrix D R ℝ := A.transpose * (A * A.transpose)⁻¹

/-- The regression coefficient is measurable as the observation matrix varies. -/
theorem measurable_gaussianRegression {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq R]
    (A : Θ → Matrix R D ℝ) (hA : Measurable A) :
    Measurable (fun θ => gaussianRegression (A θ)) := by
  unfold gaussianRegression
  exact measurable_matrix_product _ _ (measurable_matrix_transpose A hA)
    (measurable_matrix_inverse _
      (measurable_matrix_product _ _ hA (measurable_matrix_transpose A hA)))

/-- Joint measurability of the history-dependent affine Gaussian sampler. -/
theorem measurable_affineGaussian_sample {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ)
    (hm : Measurable m) (hB : Measurable B) :
    Measurable (fun θg : Θ × (D → ℝ) => m θg.1 + (B θg.1).mulVec θg.2) :=
  (hm.comp measurable_fst).add
    (measurable_varying_matrix_mulVec _ _ (hB.comp measurable_fst) measurable_snd)

/-- A measurable family of affine Gaussian laws indexed by the current history. -/
noncomputable def affineGaussianKernel {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ)
    (_hm : Measurable m) (_hB : Measurable B) : Kernel Θ (D → ℝ) :=
  ((Kernel.id : Kernel Θ Θ).prod (Kernel.const Θ (standardGaussianVector D))).map
    (fun θg => m θg.1 + (B θg.1).mulVec θg.2)

instance {Θ D : Type*} [MeasurableSpace Θ] [Fintype D]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ)
    (hm : Measurable m) (hB : Measurable B) :
    IsMarkovKernel (affineGaussianKernel m B hm hB) := by
  unfold affineGaussianKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_affineGaussian_sample m B hm hB)

/-- The explicit Gaussian law at a given history; no invertibility of the residual factor is required. -/
theorem affineGaussianKernel_apply {Θ D : Type*} [MeasurableSpace Θ] [Fintype D]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ)
    (hm : Measurable m) (hB : Measurable B) (θ : Θ) :
    affineGaussianKernel m B hm hB θ =
      (standardGaussianVector D).map (fun g => m θ + (B θ).mulVec g) := by
  unfold affineGaussianKernel
  rw [Kernel.map_apply _ (measurable_affineGaussian_sample m B hm hB), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_affineGaussian_sample m B hm hB) measurable_prodMk_left]
  rfl

/-- The joint history/vector law is the measurable affine image of history and fresh Gaussian noise. -/
theorem affineGaussianKernel_compProd {Θ D : Type*} [MeasurableSpace Θ] [Fintype D]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ)
    (hm : Measurable m) (hB : Measurable B) (ν : Measure Θ) [IsFiniteMeasure ν] :
    ν ⊗ₘ affineGaussianKernel m B hm hB =
      (ν.prod (standardGaussianVector D)).map
        (fun θg => (θg.1, m θg.1 + (B θg.1).mulVec θg.2)) := by
  ext s hs
  have hf : Measurable (fun θg : Θ × (D → ℝ) =>
      (θg.1, m θg.1 + (B θg.1).mulVec θg.2)) :=
    measurable_fst.prodMk (measurable_affineGaussian_sample m B hm hB)
  rw [Measure.compProd_apply hs, Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro θ
  rw [affineGaussianKernel_apply,
    Measure.map_apply (measurable_const.add (measurable_matrix_mulVec (B θ)))
      (measurable_prodMk_left hs)]
  rfl

/-- The zero-mean identity-factor kernel is the constant standard Gaussian law. -/
theorem affineGaussianKernel_standard {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] :
    affineGaussianKernel (fun _ : Θ => (0 : D → ℝ)) (fun _ => (1 : Matrix D D ℝ))
      measurable_const measurable_const = Kernel.const Θ (standardGaussianVector D) := by
  apply Kernel.ext
  intro θ
  rw [affineGaussianKernel_apply, Kernel.const_apply]
  simpa only [Matrix.one_mulVec, zero_add] using (Measure.map_id (μ := standardGaussianVector D))

/-- External covariates independent of the Gaussian noise give the initial conditional-Gaussian joint law. No independence among covariate components is assumed. -/
theorem gaussian_independent_covariate_start {Ω Θ D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype D] [DecidableEq D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (history : Ω → Θ) (G : Ω → D → ℝ)
    (hhistory : Measurable history) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun history G μ) :
    μ.map (fun ω => (history ω,G ω)) =
      (μ.map history) ⊗ₘ affineGaussianKernel
        (fun _ : Θ => (0 : D → ℝ)) (fun _ => (1 : Matrix D D ℝ))
        measurable_const measurable_const := by
  rw [affineGaussianKernel_standard, Measure.compProd_const]
  have h := (indepFun_iff_map_prod_eq_prod_map_map hhistory.aemeasurable hG.aemeasurable).mp hind
  simpa only [hnoise] using h

/-- A dependent pushforward of a history-indexed kernel. -/
noncomputable def historyMapKernel {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel Θ X) (F : Θ × X → Y) (_hF : Measurable F) : Kernel Θ Y :=
  ((Kernel.id : Kernel Θ Θ).prod κ).map F

instance {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel Θ X) [IsMarkovKernel κ] (F : Θ × X → Y) (hF : Measurable F) :
    IsMarkovKernel (historyMapKernel κ F hF) := by
  unfold historyMapKernel
  exact Kernel.IsMarkovKernel.map _ hF

/-- Push forward a conditional law by a measurable map that also depends on the history. -/
theorem historyMapKernel_apply {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel Θ X) [IsMarkovKernel κ] (F : Θ × X → Y) (hF : Measurable F) (θ : Θ) :
    historyMapKernel κ F hF θ = (κ θ).map (fun x => F (θ,x)) := by
  unfold historyMapKernel
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
  rfl

/-- A dependent kernel pushforward preserves the history coordinate in the joint law. -/
theorem historyMapKernel_compProd {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel Θ X) [IsMarkovKernel κ] (F : Θ × X → Y) (hF : Measurable F)
    (ν : Measure Θ) [IsFiniteMeasure ν] :
    ν ⊗ₘ historyMapKernel κ F hF = (ν ⊗ₘ κ).map (fun θx => (θx.1, F θx)) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (measurable_fst.prodMk hF) hs,
    Measure.compProd_apply ((measurable_fst.prodMk hF) hs)]
  apply lintegral_congr
  intro θ
  have hmθ : Measurable (fun x : X => F (θ,x)) := hF.comp measurable_prodMk_left
  rw [historyMapKernel_apply, Measure.map_apply hmθ
    (measurable_prodMk_left hs)]
  rfl

/-- Integrate almost-everywhere fibre disintegrations to obtain the law after one new history-dependent observation. -/
theorem causal_disintegration_step {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Θ) [IsFiniteMeasure ν]
    (κ : Kernel Θ X) [IsMarkovKernel κ]
    (F : Θ × X → Y) (hF : Measurable F)
    (η : Kernel (Θ × Y) X) [IsMarkovKernel η]
    (hdis : ∀ᵐ θ ∂ν, (κ θ).map (fun x => (F (θ,x),x)) =
      (historyMapKernel κ F hF θ) ⊗ₘ Kernel.sectR η θ) :
    (ν ⊗ₘ κ).map (fun θx => ((θx.1, F θx), θx.2)) =
      (ν ⊗ₘ historyMapKernel κ F hF) ⊗ₘ η := by
  ext s hs
  have hj : Measurable (fun θx : Θ × X => ((θx.1, F θx), θx.2)) :=
    (measurable_fst.prodMk hF).prodMk measurable_snd
  rw [Measure.map_apply hj hs, Measure.compProd_apply (hj hs),
    Measure.compProd_apply hs, Measure.lintegral_compProd
      (Kernel.measurable_kernel_prodMk_left hs)]
  apply lintegral_congr_ae
  filter_upwards [hdis] with θ hθ
  have hsection : MeasurableSet ((fun yx : Y × X => ((θ,yx.1),yx.2)) ⁻¹' s) :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hs
  have he := congrArg (fun ρ : Measure (Y × X) =>
    ρ ((fun yx => ((θ,yx.1),yx.2)) ⁻¹' s)) hθ
  dsimp only at he
  have hmθ : Measurable (fun x : X => (F (θ,x),x)) :=
    (hF.comp measurable_prodMk_left).prodMk measurable_id
  rw [Measure.map_apply hmθ hsection,
    Measure.compProd_apply hsection] at he
  simpa only [Kernel.sectR_apply] using he

/-- Posterior mean after observing A X under X = m + B G. -/
noncomputable def gaussianUpdateMean {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq R]
    (m : D → ℝ) (B : Matrix D D ℝ) (A : Matrix R D ℝ) (z : R → ℝ) : D → ℝ :=
  m + (B * gaussianRegression (A * B)).mulVec (z - A.mulVec m)

/-- Posterior residual factor after the same observation; it can be singular. -/
noncomputable def gaussianUpdateFactor {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (B : Matrix D D ℝ) (A : Matrix R D ℝ) : Matrix D D ℝ :=
  B * (1 - gaussianRegression (A * B) * (A * B))

/-- The updated regression mean is jointly measurable in past history and new response. -/
theorem measurable_gaussianUpdateMean {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A) :
    Measurable (fun θz : Θ × (R → ℝ) => gaussianUpdateMean (m θz.1) (B θz.1) (A θz.1) θz.2) := by
  have hC := measurable_matrix_product A B hA hB
  have hH := measurable_gaussianRegression _ hC
  have hBH := measurable_matrix_product _ _ hB hH
  have ho := measurable_varying_matrix_mulVec A m hA hm
  exact (hm.comp measurable_fst).add
    (measurable_varying_matrix_mulVec _ _ (hBH.comp measurable_fst)
      (measurable_snd.sub (ho.comp measurable_fst)))

/-- The updated residual factor is measurable in the past history. -/
theorem measurable_gaussianUpdateFactor {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hB : Measurable B) (hA : Measurable A) :
    Measurable (fun θ => gaussianUpdateFactor (B θ) (A θ)) := by
  have hC := measurable_matrix_product A B hA hB
  have hH := measurable_gaussianRegression _ hC
  exact measurable_matrix_product _ _ hB
    (measurable_const.sub (measurable_matrix_product _ _ hH hC))

/-- The measurable posterior kernel indexed by the extended history. -/
noncomputable def gaussianUpdateKernel {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A) :
    Kernel (Θ × (R → ℝ)) (D → ℝ) :=
  affineGaussianKernel
    (fun θz => gaussianUpdateMean (m θz.1) (B θz.1) (A θz.1) θz.2)
    (fun θz => gaussianUpdateFactor (B θz.1) (A θz.1))
    (measurable_gaussianUpdateMean m B A hm hB hA)
    ((measurable_gaussianUpdateFactor B A hB hA).comp measurable_fst)

instance {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A) :
    IsMarkovKernel (gaussianUpdateKernel m B A hm hB hA) := by
  unfold gaussianUpdateKernel
  infer_instance

/-- The explicit conditional sampler after a new linear response. -/
theorem gaussianUpdateKernel_apply {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (θ : Θ) (z : R → ℝ) :
    gaussianUpdateKernel m B A hm hB hA (θ,z) = (standardGaussianVector D).map
      (fun g => gaussianUpdateMean (m θ) (B θ) (A θ) z +
        (gaussianUpdateFactor (B θ) (A θ)).mulVec g) :=
  affineGaussianKernel_apply _ _ _ _ _

/-- Fixed-history disintegration for an affine Gaussian prior, allowing a singular residual factor. Only the new innovation covariance is assumed invertible. -/
theorem gaussian_affine_fibre_disintegration {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (θ : Θ) (hC : IsUnit ((A θ * B θ) * (A θ * B θ).transpose)) :
    (affineGaussianKernel m B hm hB θ).map (fun x => ((A θ).mulVec x,x)) =
      ((affineGaussianKernel m B hm hB θ).map (A θ).mulVec) ⊗ₘ
        Kernel.sectR (gaussianUpdateKernel m B A hm hB hA) θ := by
  let C := A θ * B θ
  let H := gaussianRegression C
  let o := (A θ).mulVec (m θ)
  have hbase := gaussian_observation_joint_law C H
    (gaussian_regression_right_inverse C hC) (gaussian_regression_projection_symmetric C)
  have hprior : Measurable (fun g : D → ℝ => m θ + (B θ).mulVec g) :=
    measurable_const.add (measurable_matrix_mulVec _)
  have hshift : Measurable (fun q : R → ℝ => o + q) := measurable_const.add measurable_id
  have hobs : (standardGaussianVector D).map (fun g => (A θ).mulVec (m θ + (B θ).mulVec g)) =
      ((standardGaussianVector D).map C.mulVec).map (fun q => o + q) := by
    rw [Measure.map_map hshift (measurable_matrix_mulVec C)]
    congr 1
    funext g
    simp [Function.comp_def, o, C, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp only [affineGaussianKernel_apply]
  have hpair : Measurable (fun x : D → ℝ => ((A θ).mulVec x,x)) :=
    (measurable_matrix_mulVec (A θ)).prodMk measurable_id
  rw [Measure.map_map hpair hprior,
    Measure.map_map (measurable_matrix_mulVec (A θ)) hprior]
  simp only [Function.comp_def]
  change (standardGaussianVector D).map
    (fun g => ((A θ).mulVec (m θ + (B θ).mulVec g), m θ + (B θ).mulVec g)) = _
  rw [hobs]
  ext s hs
  have hp : Measurable (fun g : D → ℝ =>
      ((A θ).mulVec (m θ + (B θ).mulVec g),m θ + (B θ).mulVec g)) :=
    ((measurable_matrix_mulVec _).comp hprior).prodMk hprior
  rw [Measure.map_apply hp hs, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hshift]
  have hf : Measurable (fun qg : (R → ℝ) × (D → ℝ) => (o + qg.1,m θ + (B θ).mulVec qg.2)) :=
    (measurable_const.add measurable_fst).prodMk
      (measurable_const.add ((measurable_matrix_mulVec _).comp measurable_snd))
  have he := congrArg (fun ρ : Measure ((R → ℝ) × (D → ℝ)) =>
    ρ ((fun qg => (o+qg.1,m θ+(B θ).mulVec qg.2)) ⁻¹' s)) hbase
  dsimp only at he
  have hCg : Measurable (fun g : D → ℝ => (C.mulVec g,g)) :=
    (measurable_matrix_mulVec C).prodMk measurable_id
  rw [Measure.map_apply hCg (hf hs), Measure.compProd_apply (hf hs)] at he
  have hpre : (fun g : D → ℝ =>
      ((A θ).mulVec (m θ + (B θ).mulVec g),m θ + (B θ).mulVec g)) ⁻¹' s =
      (fun g => (C.mulVec g,g)) ⁻¹'
        ((fun qg => (o+qg.1,m θ+(B θ).mulVec qg.2)) ⁻¹' s) := by
    ext g
    simp [Set.mem_preimage, o, C, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hpre, he]
  apply lintegral_congr
  intro q
  rw [gaussianObservationKernel_apply, Kernel.sectR_apply, gaussianUpdateKernel_apply]
  have hl : Measurable (fun g : D → ℝ => H.mulVec q + (1-H*C).mulVec g) :=
    measurable_const.add (measurable_matrix_mulVec _)
  have hr : Measurable (fun g : D → ℝ =>
      gaussianUpdateMean (m θ) (B θ) (A θ) (o+q) +
        (gaussianUpdateFactor (B θ) (A θ)).mulVec g) :=
    measurable_const.add (measurable_matrix_mulVec _)
  rw [Measure.map_apply hl (measurable_prodMk_left (hf hs)),
    Measure.map_apply hr (measurable_prodMk_left hs)]
  congr 1
  ext g
  simp [Set.mem_preimage, gaussianUpdateMean, gaussianUpdateFactor, H, C, o,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The response to a linear query chosen from the past history. -/
def historyLinearObservation {Θ D R : Type*} [Fintype D]
    (A : Θ → Matrix R D ℝ) (θx : Θ × (D → ℝ)) : R → ℝ :=
  (A θx.1).mulVec θx.2

/-- The next response is measurable when its linear query depends measurably on the history. -/
theorem measurable_historyLinearObservation {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] (A : Θ → Matrix R D ℝ) (hA : Measurable A) :
    Measurable (historyLinearObservation A) :=
  measurable_varying_matrix_mulVec _ _ (hA.comp measurable_fst) measurable_snd

/-- The conditional distribution of the next response given the current history. -/
noncomputable def gaussianResponseKernel {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A) : Kernel Θ (R → ℝ) :=
  historyMapKernel (affineGaussianKernel m B hm hB)
    (historyLinearObservation A) (measurable_historyLinearObservation A hA)

instance {Θ D R : Type*} [MeasurableSpace Θ] [Fintype D] [Fintype R]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A) :
    IsMarkovKernel (gaussianResponseKernel m B A hm hB hA) := by
  unfold gaussianResponseKernel
  infer_instance

/-- Exact joint-law update for a history-dependent query; innovation nondegeneracy is required only almost everywhere. -/
theorem gaussian_adaptive_joint_step {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (ν : Measure Θ) [IsFiniteMeasure ν]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (hgood : ∀ᵐ θ ∂ν, IsUnit ((A θ * B θ) * (A θ * B θ).transpose)) :
    (ν ⊗ₘ affineGaussianKernel m B hm hB).map
      (fun θx => ((θx.1, historyLinearObservation A θx),θx.2)) =
      (ν ⊗ₘ gaussianResponseKernel m B A hm hB hA) ⊗ₘ
        gaussianUpdateKernel m B A hm hB hA := by
  apply causal_disintegration_step ν (affineGaussianKernel m B hm hB)
    (historyLinearObservation A) (measurable_historyLinearObservation A hA)
    (gaussianUpdateKernel m B A hm hB hA)
  filter_upwards [hgood] with θ hθ
  simpa only [historyMapKernel_apply, historyLinearObservation] using
    gaussian_affine_fibre_disintegration m B A hm hB hA θ hθ

/-- The marginal law of the extended observation history. -/
theorem gaussian_adaptive_history_law {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] (ν : Measure Θ) [IsFiniteMeasure ν]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A) :
    (ν ⊗ₘ affineGaussianKernel m B hm hB).map
      (fun θx => (θx.1, historyLinearObservation A θx)) =
      ν ⊗ₘ gaussianResponseKernel m B A hm hB hA :=
  (historyMapKernel_compProd _ _ _ ν).symm

/-- The regular conditional law after one causal query on the canonical history/vector space. -/
theorem gaussian_adaptive_conditioning_step {Θ D R : Type*} [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (ν : Measure Θ) [IsFiniteMeasure ν]
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (hgood : ∀ᵐ θ ∂ν, IsUnit ((A θ * B θ) * (A θ * B θ).transpose)) :
    ∀ᵐ θz ∂ν ⊗ₘ gaussianResponseKernel m B A hm hB hA,
      condDistrib Prod.snd (fun θx => (θx.1, historyLinearObservation A θx))
        (ν ⊗ₘ affineGaussianKernel m B hm hB) θz =
          gaussianUpdateKernel m B A hm hB hA θz := by
  have hh := gaussian_adaptive_history_law ν m B A hm hB hA
  have hj := gaussian_adaptive_joint_step ν m B A hm hB hA hgood
  have hc := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_fst.prodMk (measurable_historyLinearObservation A hA)) measurable_snd
    (gaussianUpdateKernel m B A hm hB hA) (by rw [hh]; exact hj)
  rw [hh] at hc
  filter_upwards [hc] with θz hz
  exact hz.symm

/-- Transport the causal update to an arbitrary underlying probability space satisfying the stated conditional-Gaussian induction invariant. -/
theorem gaussian_adaptive_conditioning_of_joint_law {Ω Θ D R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (history : Ω → Θ) (X : Ω → D → ℝ) (hhistory : Measurable history) (hX : Measurable X)
    (m : Θ → D → ℝ) (B : Θ → Matrix D D ℝ) (A : Θ → Matrix R D ℝ)
    (hm : Measurable m) (hB : Measurable B) (hA : Measurable A)
    (hlaw : μ.map (fun ω => (history ω, X ω)) = ν ⊗ₘ affineGaussianKernel m B hm hB)
    (hgood : ∀ᵐ θ ∂ν, IsUnit ((A θ * B θ) * (A θ * B θ).transpose)) :
    ∀ᵐ θz ∂μ.map (fun ω => (history ω, (A (history ω)).mulVec (X ω))),
      condDistrib X (fun ω => (history ω, (A (history ω)).mulVec (X ω))) μ θz =
        gaussianUpdateKernel m B A hm hB hA θz := by
  have hpair : Measurable (fun ω => (history ω,X ω)) := hhistory.prodMk hX
  have hobs : Measurable (fun θx : Θ × (D → ℝ) => (θx.1, historyLinearObservation A θx)) :=
    measurable_fst.prodMk (measurable_historyLinearObservation A hA)
  have hnew : Measurable (fun ω => (history ω, (A (history ω)).mulVec (X ω))) := hobs.comp hpair
  have hnewlaw : μ.map (fun ω => (history ω, (A (history ω)).mulVec (X ω))) =
      ν ⊗ₘ gaussianResponseKernel m B A hm hB hA := by
    rw [← gaussian_adaptive_history_law ν m B A hm hB hA,
      ← hlaw, Measure.map_map hobs hpair]
    rfl
  have hnewjoint : μ.map (fun ω => ((history ω,(A (history ω)).mulVec (X ω)),X ω)) =
      (ν ⊗ₘ gaussianResponseKernel m B A hm hB hA) ⊗ₘ
        gaussianUpdateKernel m B A hm hB hA := by
    rw [← gaussian_adaptive_joint_step ν m B A hm hB hA hgood, ← hlaw,
      Measure.map_map (hobs.prodMk measurable_snd) hpair]
    rfl
  have hc := condDistrib_ae_eq_of_measure_eq_compProd hnew hX
    (gaussianUpdateKernel m B A hm hB hA) (by rw [hnewlaw]; exact hnewjoint)
  filter_upwards [hc] with θz hz
  exact hz.symm

end AmpLean
