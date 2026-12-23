import AmpLean.GaussianEuclideanRows
import AmpLean.LipschitzProductMoments
import AmpLean.SourceOnsagerStein

/-! Stein identification for the Euclidean covariate/field row used by the
PL(2) induction. The Gaussian factor need not be a chosen square root.
Second covariate moments and joint Lipschitz regularity provide query L2
integrability, including a nonzero value at the origin. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem euclidean_coordinate_lipschitz {R : Type*} [Fintype R] (r : R) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ R => x r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using PiLp.norm_apply_le (x-y) r

theorem euclideanGaussianRow_query_memLp {C R D : Type*}
    [Fintype C] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (he : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    {φ : EuclideanSpace ℝ (C ⊕ R) → ℝ} {A : ℝ≥0} (hφ : LipschitzWith A φ) :
    MemLp φ 2 (euclideanGaussianRowLaw η L) := by
  letI : IsProbabilityMeasure (euclideanGaussianRowLaw η L) :=
    isProbabilityMeasure_map (measurable_euclideanGaussianRow L).aemeasurable
  apply (memLp_two_iff_integrable_sq hφ.continuous.measurable.aestronglyMeasurable).mpr
  simpa only [pow_two] using lipschitz_product_integrable (euclideanGaussianRowLaw η L)
    (euclideanGaussianRowLaw_norm_sq_integrable η L he) hφ hφ

theorem euclideanGaussianRow_query_stein {C R D : Type*}
    [Fintype C] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (he : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (dφ : EuclideanSpace ℝ (C ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    {A B : ℝ≥0} (hφ : LipschitzWith A φ) (hdm : Measurable dφ)
    (hd : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryEquiv C R (e,v)))
      (dφ (euclideanHistoryEquiv C R (e,w))) w)
    (hb : ∀ x, ‖dφ x‖₊ ≤ B) (r : R) :
    (∫ x, φ x*x (Sum.inr r) ∂euclideanGaussianRowLaw η L) =
      ∑ a, (L*L.transpose) r a *
        ∫ x, dφ x (Pi.single a 1) ∂euclideanGaussianRowLaw η L := by
  have hmap := measurable_euclideanGaussianRow (C := C) L
  have hpush : MeasurePreserving
      (fun z : (C → ℝ) × (D → ℝ) => euclideanHistoryEquiv C R (z.1,L.mulVec z.2))
      (η.prod (standardGaussianVector D)) (euclideanGaussianRowLaw η L) := ⟨hmap,rfl⟩
  have hf := (euclideanGaussianRow_query_memLp η L he hφ).comp_measurePreserving hpush
  have hdf (a : R) : Integrable
      (fun z : (C → ℝ) × (D → ℝ) =>
        dφ (euclideanHistoryEquiv C R (z.1,L.mulVec z.2)) (Pi.single a 1))
      (η.prod (standardGaussianVector D)) := by
    apply (integrable_const (B : ℝ)).mono'
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : R → ℝ)).continuous.measurable.comp
        (hdm.comp hmap)).aestronglyMeasurable)
    filter_upwards [] with z
    calc
      _ ≤ ‖dφ (euclideanHistoryEquiv C R (z.1,L.mulVec z.2))‖ *
          ‖(Pi.single a 1 : R → ℝ)‖ := (dφ _).le_opNorm _
      _ ≤ B := by
        simp only [Pi.norm_single, norm_one, mul_one]
        exact_mod_cast hb _
  have hs := gaussian_covariate_stein η L
    (fun e w => φ (euclideanHistoryEquiv C R (e,w)))
    (fun e w => dφ (euclideanHistoryEquiv C R (e,w))) hd hf hdf r
  have hleft : (∫ x, φ x*x (Sum.inr r) ∂euclideanGaussianRowLaw η L) =
      ∫ z : (C → ℝ) × (D → ℝ), L.mulVec z.2 r *
        φ (euclideanHistoryEquiv C R (z.1,L.mulVec z.2))
        ∂η.prod (standardGaussianVector D) := by
    rw [euclideanGaussianRowLaw, integral_map hmap.aemeasurable
      (hφ.continuous.measurable.mul (euclidean_coordinate_lipschitz (Sum.inr r)).continuous.measurable).aestronglyMeasurable]
    simp only [euclideanHistoryEquiv_field, mul_comm]
  have hright (a : R) : (∫ x, dφ x (Pi.single a 1) ∂euclideanGaussianRowLaw η L) =
      ∫ z : (C → ℝ) × (D → ℝ),
        dφ (euclideanHistoryEquiv C R (z.1,L.mulVec z.2)) (Pi.single a 1)
        ∂η.prod (standardGaussianVector D) := by
    exact integral_map hmap.aemeasurable
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : R → ℝ)).continuous.measurable.comp
        hdm).aestronglyMeasurable)
  rw [hleft]
  simp_rw [hright]
  exact hs

theorem euclideanGaussianRow_query_regression {C R D : Type*}
    [Fintype C] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (he : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (dφ : EuclideanSpace ℝ (C ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    {A B : ℝ≥0} (hφ : LipschitzWith A φ) (hdm : Measurable dφ)
    (hd : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryEquiv C R (e,v)))
      (dφ (euclideanHistoryEquiv C R (e,w))) w)
    (hb : ∀ x, ‖dφ x‖₊ ≤ B)
    (K : Matrix R R ℝ) (hcov : L*L.transpose = K) (hK : IsUnit K) (lam : ℝ) :
    K⁻¹.mulVec (fun r => lam * ∫ x, φ x*x (Sum.inr r) ∂euclideanGaussianRowLaw η L) =
      fun r => lam * ∫ x, dφ x (Pi.single r 1) ∂euclideanGaussianRowLaw η L := by
  have hs := euclideanGaussianRow_query_stein η L he φ dφ hφ hdm hd hb
  have hv : (fun r => lam * ∫ x, φ x*x (Sum.inr r) ∂euclideanGaussianRowLaw η L) =
      K.mulVec (fun r => lam * ∫ x, dφ x (Pi.single r 1) ∂euclideanGaussianRowLaw η L) := by
    funext r
    rw [hs r, hcov]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hK), Matrix.one_mulVec]

theorem sourceMomentReaction_euclidean_gaussian {R S : Type*} {C : S → Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    {p : ℕ} (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (L : S → Matrix R R ℝ) (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hcov : ∀ s, L s*(L s).transpose = sourceMomentKernel γ Q s)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) (lam : S → ℝ)
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (dφ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (A B : S → Option R → ℝ≥0)
    (hφ : ∀ s l, LipschitzWith (A s l) (φ s l)) (hdm : ∀ s l, Measurable (dφ s l))
    (hd : ∀ s l e w, HasFDerivAt (fun v => φ s l (euclideanHistoryEquiv (C s) R (e,v)))
      (dφ s l (euclideanHistoryEquiv (C s) R (e,w))) w)
    (hb : ∀ s l x, ‖dφ s l x‖₊ ≤ B s l) :
    sourceMomentReaction γ Q
      (fun s l r => lam s * ∫ x, φ s l x*x (Sum.inr r) ∂euclideanGaussianRowLaw (η s) (L s)) =
      sourcePopulationReaction γ lam Q
        (fun s l r => ∫ x, dφ s l x (Pi.single r 1) ∂euclideanGaussianRowLaw (η s) (L s)) := by
  apply sourceMomentReaction_eq_population
  intro s l r
  exact congrFun (euclideanGaussianRow_query_regression (η s) (L s) (he s) (φ s l)
    (dφ s l) (hφ s l) (hdm s l) (hd s l) (hb s l) _ (hcov s) (hK s) (lam s)) r

end AmpLean
