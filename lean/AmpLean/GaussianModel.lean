import AmpLean.GramCoercivity

/-! Finite-product Gaussian noise for the ordered tensor response in Appendix D.
The covariance formulas use deterministic queries. `GaussianSourceHistory`
treats adaptive queries by conditioning on previous responses.

The coupling uses one Gaussian vector for both square-root maps and permits
singular covariances. `FiniteSourceInnovationCoupling` gives the finite-rank
comparison under query Gram bounds, and `SourceHistoryInnovationCoupling`
integrates it over the random history. -/

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace AmpLean

/-- A standard Gaussian has finite exponential moments on the entire real line. -/
theorem standardGaussian_exp_domain {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : μ.map X = gaussianReal 0 1) :
    integrableExpSet X μ = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  by_contra h
  have hz := mgf_undef h
  rw [mgf_gaussianReal hX] at hz
  exact Real.exp_ne_zero _ hz

/-- Second-moment integrability is derived from the actual Gaussian law. -/
theorem standardGaussian_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : μ.map X = gaussianReal 0 1) :
    MemLp X 2 μ := by
  have h : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [standardGaussian_exp_domain hX, interior_univ]
    trivial
  exact memLp_of_mem_interior_integrableExpSet h 2

/-- The standard Gaussian mean, obtained by differentiating its MGF. -/
theorem standardGaussian_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : μ.map X = gaussianReal 0 1) :
    ∫ ω, X ω ∂μ = 0 := by
  have ht : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [standardGaussian_exp_domain hX, interior_univ]
    trivial
  have hm : mgf X μ = fun t : ℝ => Real.exp (t^2/2) := by
    ext t
    simp [mgf_gaussianReal hX]
  rw [← deriv_mgf_zero ht, hm]
  have hd := (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).exp
  simpa using hd.deriv

/-- The standard Gaussian second moment, obtained from its second MGF derivative. -/
theorem standardGaussian_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : μ.map X = gaussianReal 0 1) :
    ∫ ω, X ω ^ 2 ∂μ = 1 := by
  have ht : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [standardGaussian_exp_domain hX, interior_univ]
    trivial
  have hm : mgf X μ = fun t : ℝ => Real.exp (t^2/2) := by
    ext t
    simp [mgf_gaussianReal hX]
  have hd : deriv (fun t : ℝ => Real.exp (t^2/2)) =
      fun t => Real.exp (t^2/2) * t := by
    ext t
    convert ((((hasDerivAt_id t).pow 2).div_const 2).exp).deriv using 1
    simp only [id_eq]
    ring
  change (∫ ω, (X ^ 2) ω ∂μ) = 1
  rw [← iteratedDeriv_mgf_zero ht 2, hm, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, hd]
  have hdd := ((((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).exp.mul (hasDerivAt_id 0))
  simpa using hdd.deriv

noncomputable def standardGaussianVector (D : Type*) [Fintype D] : Measure (D → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance {D : Type*} [Fintype D] : IsProbabilityMeasure (standardGaussianVector D) := by
  unfold standardGaussianVector
  infer_instance

/-- Each coordinate of the finite product has the standard Gaussian law. -/
theorem standardGaussianVector_marginal {D : Type*} [Fintype D] (i : D) :
    (standardGaussianVector D).map (fun g => g i) = gaussianReal 0 1 := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have he : (fun g : D → ℝ => g i) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ => Set.univ) i s) := by
    ext g
    simp [Set.mem_pi, Function.update_apply, apply_ite]
  rw [he, standardGaussianVector, Measure.pi_pi]
  simp [Function.update_apply, apply_ite]

/-- The coordinate family is independent under the finite product measure. -/
theorem standardGaussianVector_independent {D : Type*} [Fintype D] :
    iIndepFun (fun i (g : D → ℝ) => g i) (standardGaussianVector D) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  simp only [standardGaussianVector_marginal]
  exact Measure.map_id

/-- The uncentered coordinate second moments are the identity matrix. -/
theorem standardGaussianVector_cross_moment {D : Type*} [Fintype D]
    [DecidableEq D] (i j : D) :
    ∫ g, g i * g j ∂standardGaussianVector D = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simpa [pow_two] using standardGaussian_second_moment (standardGaussianVector_marginal i)
  · have hi := standardGaussian_memLp (standardGaussianVector_marginal i)
    have hj := standardGaussian_memLp (standardGaussianVector_marginal j)
    have h := (standardGaussianVector_independent.indepFun hij).integral_mul_of_integrable
      (hi.integrable (by norm_num)) (hj.integrable (by norm_num))
    simpa [hij, standardGaussian_mean (standardGaussianVector_marginal i),
      standardGaussian_mean (standardGaussianVector_marginal j)] using h

/-- Every deterministic linear response is centered. -/
theorem standardGaussianVector_linear_mean {D : Type*} [Fintype D] (a : D → ℝ) :
    ∫ g, (∑ i, a i * g i) ∂standardGaussianVector D = 0 := by
  rw [integral_finset_sum]
  · simp [integral_const_mul, standardGaussian_mean (standardGaussianVector_marginal _)]
  · intro i hi
    exact ((standardGaussian_memLp (standardGaussianVector_marginal i)).integrable
      (by norm_num)).const_mul _

/-- Two deterministic linear forms have their coefficient inner product as covariance. -/
theorem standardGaussianVector_linear_cross_moment {D : Type*} [Fintype D]
    [DecidableEq D] (a b : D → ℝ) :
    ∫ g, (∑ i, a i * g i) * (∑ j, b j * g j) ∂standardGaussianVector D =
      ∑ i, a i * b i := by
  have hi (i j : D) : Integrable (fun g : D → ℝ => (a i * b j) * (g i * g j))
      (standardGaussianVector D) :=
    ((standardGaussian_memLp (standardGaussianVector_marginal i)).integrable_mul
      (standardGaussian_memLp (standardGaussianVector_marginal j))).const_mul _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hr (g : D → ℝ) (i j : D) : a i * g i * (b j * g j) =
      (a i * b j) * (g i * g j) := by ring
  simp_rw [hr]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j), integral_const_mul,
    standardGaussianVector_cross_moment]
  simp

/-- Each scaled coordinate has its exact scalar Gaussian law. -/
theorem standardGaussianVector_scaled_marginal {D : Type*} [Fintype D]
    (i : D) (c : ℝ) :
    (standardGaussianVector D).map (fun g => c * g i) =
      gaussianReal 0 ⟨c^2, sq_nonneg c⟩ := by
  have he : (standardGaussianVector D).map (fun g => c * g i) =
      ((standardGaussianVector D).map (fun g => g i)).map (fun x => c * x) :=
    (Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply i)).symm
  rw [he, standardGaussianVector_marginal, gaussianReal_map_const_mul]
  simp

/-- The MGF of an arbitrary linear functional of the product Gaussian. -/
theorem standardGaussianVector_linear_mgf {D : Type*} [Fintype D]
    (a : D → ℝ) (t : ℝ) :
    mgf (fun g => ∑ i, a i * g i) (standardGaussianVector D) t =
      Real.exp ((∑ i, (a i)^2) * t^2 / 2) := by
  have hind := standardGaussianVector_independent.comp
    (fun i (x : ℝ) => a i * x) (fun i => measurable_const.mul measurable_id)
  have hm := hind.mgf_sum
    (fun i => measurable_const.mul (measurable_pi_apply i)) Finset.univ (t := t)
  have hsum : (∑ i, (fun x : ℝ => a i * x) ∘ (fun g : D → ℝ => g i)) =
      fun g => ∑ i, a i * g i := by
    ext g
    simp [Function.comp_def]
  rw [hsum] at hm
  rw [hm]
  calc
    _ = ∏ i, Real.exp ((a i)^2 * t^2 / 2) := by
      apply Finset.prod_congr rfl
      intro i hi
      simpa only [zero_mul, zero_add, NNReal.coe_mk] using
        mgf_gaussianReal (standardGaussianVector_scaled_marginal i (a i)) t
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.sum_mul]

/-- Every linear functional has a Gaussian law, including zero variance.
This identifies joint Gaussianity by linear projections, not merely moments. -/
theorem standardGaussianVector_linear_law {D : Type*} [Fintype D]
    (a : D → ℝ) :
    (standardGaussianVector D).map (fun g => ∑ i, a i * g i) =
      gaussianReal 0 ⟨∑ i, (a i)^2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩ := by
  let v : ℝ≥0 := ⟨∑ i, (a i)^2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩
  have hm : mgf (fun g => ∑ i, a i * g i) (standardGaussianVector D) =
      mgf id (gaussianReal 0 v) := by
    ext t
    rw [standardGaussianVector_linear_mgf,
      mgf_gaussianReal (show (gaussianReal 0 v).map id = gaussianReal 0 v from Measure.map_id)]
    simp [v]
  have hdom : integrableExpSet (fun g => ∑ i, a i * g i) (standardGaussianVector D) = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    by_contra hn
    have hz := mgf_undef hn
    rw [standardGaussianVector_linear_mgf] at hz
    exact Real.exp_ne_zero _ hz
  have hc : complexMGF (fun g => ∑ i, a i * g i) (standardGaussianVector D) =
      complexMGF id (gaussianReal 0 v) := by
    ext z
    apply eqOn_complexMGF_of_mgf hm
    simp [hdom]
  simpa [v] using Measure.ext_of_complexMGF_eq
    (show AEMeasurable (fun g : D → ℝ => ∑ i, a i * g i) (standardGaussianVector D) from by
      exact (Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))).aemeasurable)
    aemeasurable_id hc

/-- The centered covariance of the actual random vector A g is A Aᵀ. -/
theorem standardGaussianVector_matrix_covariance {D R : Type*} [Fintype D]
    [DecidableEq D] (A : Matrix R D ℝ) (r s : R) :
    ∫ g, (A.mulVec g r - ∫ h, A.mulVec h r ∂standardGaussianVector D) *
      (A.mulVec g s - ∫ h, A.mulVec h s ∂standardGaussianVector D)
      ∂standardGaussianVector D = (A * A.transpose) r s := by
  simp only [Matrix.mulVec, dotProduct]
  rw [standardGaussianVector_linear_mean, standardGaussianVector_linear_mean]
  simp only [sub_zero]
  exact standardGaussianVector_linear_cross_moment (A r) (A s)

/-- The normalized Hamiltonian gradient from D.3 has the stated covariance for frozen queries. -/
theorem finiteSourceResponse_gaussian_covariance {p : ℕ} {D R : Type*}
    [Fintype D] [Fintype R] [DecidableEq D]
    (F : Matrix D R ℝ) (γ : (Fin p → D) → ℝ) (r s : R × D) :
    ∫ G, ((finiteSourceResponseMatrix F γ).mulVec G r) *
      ((finiteSourceResponseMatrix F γ).mulVec G s)
      ∂standardGaussianVector (Fin p → D) =
      finiteSourceResponseCovariance F γ r s :=
  standardGaussianVector_linear_cross_moment _ _

/-- Every coordinate of a deterministic linear response is square-integrable. -/
theorem standardGaussianVector_matrix_memLp {D R : Type*} [Fintype D]
    (A : Matrix R D ℝ) (r : R) :
    MemLp (fun g => A.mulVec g r) 2 (standardGaussianVector D) :=
  memLp_finset_sum _ (fun i _ =>
    (standardGaussian_memLp (standardGaussianVector_marginal i)).const_mul (A r i))

/-- The expected squared Euclidean norm equals the squared Frobenius norm. -/
theorem standardGaussianVector_matrix_energy {D R : Type*} [Fintype D]
    [DecidableEq D] [Fintype R] (A : Matrix R D ℝ) :
    ∫ g, (∑ r, (A.mulVec g r)^2) ∂standardGaussianVector D =
      ∑ r, ∑ i, (A r i)^2 := by
  rw [integral_finset_sum _ (fun r _ => (standardGaussianVector_matrix_memLp A r).integrable_sq)]
  apply Finset.sum_congr rfl
  intro r hr
  simpa only [pow_two, Matrix.mulVec, dotProduct] using
    standardGaussianVector_linear_cross_moment (A r) (A r)

/-- Common-noise square-root coupling: exact expected squared Euclidean error. -/
theorem psdGaussian_coupling_energy {D : Type*} [Fintype D] [DecidableEq D]
    (A B : Matrix D D ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∫ g, (∑ i, (hA.sqrt.mulVec g i - hB.sqrt.mulVec g i)^2)
      ∂standardGaussianVector D = ∑ i, ∑ j, (hA.sqrt i j - hB.sqrt i j)^2 := by
  simpa only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.sub_apply] using
    standardGaussianVector_matrix_energy (hA.sqrt - hB.sqrt)

/-- A principal-square-root Gaussian construction realizes its PSD covariance, including singular cases. -/
theorem psdGaussian_covariance {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (hA : A.PosSemidef) (i j : D) :
    ∫ g, hA.sqrt.mulVec g i * hA.sqrt.mulVec g j ∂standardGaussianVector D = A i j := by
  have ht : hA.sqrt.transpose = hA.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hA.posSemidef_sqrt.isHermitian
  change (∫ g, (∑ k, hA.sqrt i k * g k) * (∑ k, hA.sqrt j k * g k)
    ∂standardGaussianVector D) = A i j
  rw [standardGaussianVector_linear_cross_moment]
  change (hA.sqrt * hA.sqrt.transpose) i j = A i j
  rw [ht, hA.sqrt_mul_self]

/-- A finite-dimensional tail bound for normalized common-noise coupling error; no rank bound is assumed here. -/
theorem psdGaussian_coupling_normalized_tail {D : Type*} [Fintype D] [DecidableEq D]
    (A B : Matrix D D ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    (standardGaussianVector D).real
      {g | ε ≤ (∑ i, (hA.sqrt.mulVec g i - hB.sqrt.mulVec g i)^2) / d} ≤
      (∑ i, ∑ j, (hA.sqrt i j - hB.sqrt i j)^2) / (d * ε) := by
  have hi : Integrable
      (fun g => (∑ i, (hA.sqrt.mulVec g i - hB.sqrt.mulVec g i)^2) / d)
      (standardGaussianVector D) :=
    (integrable_finset_sum _ (fun i _ =>
      ((standardGaussianVector_matrix_memLp hA.sqrt i).sub
        (standardGaussianVector_matrix_memLp hB.sqrt i)).integrable_sq)).div_const d
  have hnonneg : 0 ≤ᵐ[standardGaussianVector D]
      (fun g => (∑ i, (hA.sqrt.mulVec g i - hB.sqrt.mulVec g i)^2) / d) :=
    Filter.Eventually.of_forall (fun g => div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hd.le)
  have h := mul_meas_ge_le_integral_of_nonneg hnonneg hi ε
  rw [integral_div, psdGaussian_coupling_energy] at h
  have hh := (le_div_iff₀ hε).mpr (by simpa [mul_comm] using h)
  simpa [div_div] using hh

end AmpLean
