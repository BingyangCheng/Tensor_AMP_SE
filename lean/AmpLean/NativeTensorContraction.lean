import AmpLean.RectangularGaussianNorm
import AmpLean.NativeFiniteCalculus
import AmpLean.NativeRowBounds

/-! The rectangular scalar tensor form and the actual native contraction
use exactly the same Gaussian coordinates. These pointwise bounds do not
assume independence between the queries and the tensor. -/

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 2000000
universe u
section Contraction
variable {M : Type*} {I₀ : Type u} {I : M → Type u}
    [Fintype M] [DecidableEq M] [Fintype I₀] [∀ m, Fintype (I m)]

def nativeAmbientIndex (I₀ : Type u) (I : M → Type u) : Option M → Type u
  | none => I₀
  | some m => I m

instance (m : Option M) : Fintype (nativeAmbientIndex I₀ I m) := by
  cases m <;> dsimp [nativeAmbientIndex] <;> infer_instance

noncomputable def nativeTensorForm (G : (I₀ × ((m : M) → I m)) → ℝ) :
    ContinuousMultilinearMap ℝ
      (fun m : Option M => EuclideanSpace ℝ (nativeAmbientIndex I₀ I m)) ℝ :=
  rectangularTensorForm (fun w => G (w none,fun m => w (some m)))

noncomputable def nativeTensorArguments (z : EuclideanSpace ℝ I₀)
    (q : (m : M) → EuclideanSpace ℝ (I m)) :
    (m : Option M) → EuclideanSpace ℝ (nativeAmbientIndex I₀ I m)
  | none => z
  | some m => q m

theorem nativeTensorForm_apply (G : (I₀ × ((m : M) → I m)) → ℝ)
    (z : EuclideanSpace ℝ I₀) (q : (m : M) → EuclideanSpace ℝ (I m)) :
    nativeTensorForm G (nativeTensorArguments z q) =
      ∑ i₀, ∑ i, G (i₀,i) * z i₀ * ∏ m, q m (i m) := by
  unfold nativeTensorForm
  rw [rectangularTensorForm_apply]
  rw [← Equiv.sum_comp (Equiv.piOptionEquivProd
    (β := nativeAmbientIndex I₀ I)).symm
    (fun w => G (w none,fun m => w (some m)) *
      ∏ m, nativeTensorArguments z q m (w m)), Fintype.sum_prod_type]
  simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply,
    nativeTensorArguments, mul_assoc]
  rfl

noncomputable def nativeTensorContraction (G : (I₀ × ((m : M) → I m)) → ℝ)
    (q : (m : M) → EuclideanSpace ℝ (I m)) : EuclideanSpace ℝ I₀ :=
  (WithLp.equiv 2 (I₀ → ℝ)).symm (fun i₀ => ∑ i, G (i₀,i) * ∏ m, q m (i m))

theorem nativeTensorContraction_inner (G : (I₀ × ((m : M) → I m)) → ℝ)
    (q : (m : M) → EuclideanSpace ℝ (I m)) (z : EuclideanSpace ℝ I₀) :
    @inner ℝ _ _ z (nativeTensorContraction G q) =
      nativeTensorForm G (nativeTensorArguments z q) := by
  rw [nativeTensorForm_apply]
  simp only [PiLp.inner_apply, nativeTensorContraction, WithLp.equiv_symm_pi_apply,
    RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i₀ hi₀
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem nativeTensorContraction_norm_bound (G : (I₀ × ((m : M) → I m)) → ℝ)
    (q : (m : M) → EuclideanSpace ℝ (I m)) :
    ‖nativeTensorContraction G q‖ ≤ ‖nativeTensorForm G‖ * ∏ m, ‖q m‖ := by
  let y := nativeTensorContraction G q
  have h : ‖y‖^2 ≤ ‖nativeTensorForm G‖ * (‖y‖ * ∏ m, ‖q m‖) := by
    calc
      _ = ‖@inner ℝ _ _ y y‖ := by
        rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ‖nativeTensorForm G (nativeTensorArguments y q)‖ := by
        rw [nativeTensorContraction_inner]
      _ ≤ ‖nativeTensorForm G‖ *
          ∏ m : Option M, ‖nativeTensorArguments y q m‖ :=
        (nativeTensorForm G).le_opNorm _
      _ = _ := by rw [Fintype.prod_option]; rfl
  by_cases hy : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [hy]
    positivity
  · have hypos := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    change ‖y‖ ≤ _
    nlinarith

theorem measurable_nativeTensorNorm :
    Measurable (fun G : (I₀ × ((m : M) → I m)) → ℝ => ‖nativeTensorForm G‖) := by
  unfold nativeTensorForm
  exact (continuous_rectangularTensorForm.comp (by fun_prop)).norm.measurable

end Contraction

theorem standardGaussianVector_reindex {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) :
    (standardGaussianVector A).map (fun g b => g (e.symm b)) =
      standardGaussianVector B := by
  simpa only [standardGaussianVector, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft', eq_rec_constant] using
    (measurePreserving_piCongrLeft (fun _ : B => gaussianReal 0 1) e).map_eq

theorem nativeTensorNorm_tail {M : Type*} {I₀ : Type u} {I : M → Type u}
    [Fintype M] [DecidableEq M] [Fintype I₀] [∀ m, Fintype (I m)] :
    (standardGaussianVector (I₀ × ((m : M) → I m))).real
      {G | rectangularGaussianThreshold (Fintype.card M + 1) 1 *
        Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) <
        ‖nativeTensorForm G‖} ≤
      2*Real.exp (-((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ))) := by
  classical
  let e := (Equiv.piOptionEquivProd (β := nativeAmbientIndex I₀ I)).symm
  let r := fun (G : (I₀ × ((m : M) → I m)) → ℝ) w => G (e.symm w)
  have hr : Measurable r := by fun_prop
  have hlaw : (standardGaussianVector (I₀ × ((m : M) → I m))).map r =
      standardGaussianVector ((m : Option M) → nativeAmbientIndex I₀ I m) :=
    standardGaussianVector_reindex e
  let E : Set (((m : Option M) → nativeAmbientIndex I₀ I m) → ℝ) :=
    {g | rectangularGaussianThreshold (Fintype.card M + 1) 1 *
      Real.sqrt ((Fintype.card I₀ : ℝ) + ∑ m, (Fintype.card (I m) : ℝ)) <
      ‖rectangularTensorForm g‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    continuous_rectangularTensorForm.norm.measurable
  have hmap : (standardGaussianVector (I₀ × ((m : M) → I m))).real (r ⁻¹' E) =
      (standardGaussianVector ((m : Option M) → nativeAmbientIndex I₀ I m)).real E := by
    rw [← hlaw]
    change ((standardGaussianVector (I₀ × ((m : M) → I m))) (r ⁻¹' E)).toReal =
      (((standardGaussianVector (I₀ × ((m : M) → I m))).map r) E).toReal
    rw [Measure.map_apply hr hE]
  change (standardGaussianVector (I₀ × ((m : M) → I m))).real (r ⁻¹' E) ≤ _
  rw [hmap]
  simpa [E, rectangularGaussianThreshold, Fintype.card_option, Fintype.sum_option,
    nativeAmbientIndex] using
    rectangular_gaussian_norm_sqrt_dim_tail
      (M := Option M) (I := nativeAmbientIndex I₀ I) (fun _ => (1 : ℝ))
      1 (by norm_num) (fun _ => by norm_num) 1 (by norm_num)

end AmpLean
