import AmpLean.SourcePopulationContinuity
import AmpLean.GaussianConditioning

/-! The same-degree Gaussian fill and its population limit. Two independent
Gaussian coordinate blocks have exactly the full law of the square-root
amplitudes. These amplitudes are strictly positive at positive fill and converge
to nonnegative target amplitudes. The actual source factors and reactions then
converge by the population recursion theorem. Query dither is a separate step. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

noncomputable def sameDegreeFillAmplitudes {J : Type*} (γ : J → ℝ) (ε τ : ℝ) : J → ℝ :=
  fun j => Real.sqrt ((γ j)^2 + ε*τ)

theorem sameDegreeFillAmplitudes_square {J : Type*} (γ : J → ℝ) (ε τ : ℝ)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (j : J) :
    (sameDegreeFillAmplitudes γ ε τ j)^2 = (γ j)^2 + ε*τ :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hε hτ))

theorem sameDegreeFillAmplitudes_lower {J : Type*} (γ : J → ℝ) (ε τ : ℝ) (j : J) :
    Real.sqrt (ε*τ) ≤ sameDegreeFillAmplitudes γ ε τ j := by
  apply Real.sqrt_le_sqrt
  linarith [sq_nonneg (γ j)]

theorem sameDegreeFillAmplitudes_positive {J : Type*} (γ : J → ℝ) (ε τ : ℝ)
    (hε : 0 < ε) (hτ : 0 < τ) (j : J) :
    0 < sameDegreeFillAmplitudes γ ε τ j :=
  (Real.sqrt_pos.mpr (mul_pos hε hτ)).trans_le (sameDegreeFillAmplitudes_lower γ ε τ j)

theorem sameDegreeFillAmplitudes_tendsto {J : Type*} (γ : J → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (τ : ℝ) :
    Tendsto (fun n => sameDegreeFillAmplitudes γ (ε n) τ) atTop (𝓝 γ) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have harg : Tendsto (fun n => (γ j)^2 + ε n*τ) atTop (𝓝 ((γ j)^2)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hε.mul_const τ)
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hγ j)] using
    (Real.continuous_sqrt.tendsto ((γ j)^2)).comp harg

theorem sameDegreeFill_gaussian_law {J : Type*} [Fintype J] [DecidableEq J]
    (γ : J → ℝ) (ε τ : ℝ) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) :
    (standardGaussianVector (J ⊕ J)).map
      (fun g j => γ j*g (Sum.inl j) + Real.sqrt (ε*τ)*g (Sum.inr j)) =
    (standardGaussianVector J).map
      (fun g j => sameDegreeFillAmplitudes γ ε τ j*g j) := by
  let F : Matrix J (J ⊕ J) ℝ :=
    Matrix.fromCols (Matrix.diagonal γ) (Matrix.diagonal (fun _ => Real.sqrt (ε*τ)))
  let B : Matrix J J ℝ := Matrix.diagonal (sameDegreeFillAmplitudes γ ε τ)
  have hcov : F*F.transpose = B*B.transpose := by
    dsimp [F,B]
    simp only [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_add]
    apply congrArg (Matrix.diagonal : (J → ℝ) → Matrix J J ℝ)
    funext j
    have hfill := sameDegreeFillAmplitudes_square γ ε τ hε hτ j
    have hs := Real.sq_sqrt (mul_nonneg hε hτ)
    change γ j*γ j + Real.sqrt (ε*τ)*Real.sqrt (ε*τ) =
      sameDegreeFillAmplitudes γ ε τ j*sameDegreeFillAmplitudes γ ε τ j
    nlinarith
  have hF : F.mulVec = fun g j => γ j*g (Sum.inl j) + Real.sqrt (ε*τ)*g (Sum.inr j) := by
    funext g j
    simp [F,Matrix.mulVec,dotProduct,Matrix.fromCols,Fintype.sum_sum_type,Matrix.diagonal_apply]
  have hB : B.mulVec = fun g j => sameDegreeFillAmplitudes γ ε τ j*g j := by
    funext g j
    simp [B,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  simpa only [hF,hB] using gaussian_linear_image_eq_of_covariance_eq F B hcov

section Population
variable {S : Type} {C : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (γ : (Fin p → S) → ℝ) (hγ : ∀ u, 0 ≤ γ u)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (τ : ℝ)
    (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)

include hη hγ hε hlam

theorem sourceFilledPopulationLaw_tendsto (T : ℕ)
    (hφ : ∀ t < T, ∀ s l, LipschitzWith (A t s l) (φ t s l)) (s : S) :
    Tendsto (fun n => wassersteinTwo
      (gaussianHistorySecondMomentLaw (η s)
        (sourcePopulationFactor η (sameDegreeFillAmplitudes γ (ε n) τ) lam φ T s) (hη s))
      (gaussianHistorySecondMomentLaw (η s) (sourcePopulationFactor η γ lam φ T s) (hη s)))
      atTop (𝓝 0) :=
  sourcePopulationLaw_tendsto_amplitudes η hη _ γ (sameDegreeFillAmplitudes_tendsto γ hγ ε hε τ)
    lam hlam φ A T hφ s

theorem sourceFilledPopulationReaction_tendsto (T : ℕ)
    (hφ : ∀ t ≤ T, ∀ s l, LipschitzWith (A t s l) (φ t s l))
    (dφ : (s : S) → Option (GaussianStackIndex Unit T) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T) →
      (GaussianStackIndex Unit T → ℝ) →L[ℝ] ℝ)
    (B : S → Option (GaussianStackIndex Unit T) → ℝ≥0)
    (hd : ∀ s l, LipschitzWith (B s l) (dφ s l)) :
    Tendsto (fun n => sourceGaussianPopulationReaction η
      (sourcePopulationFactor η (sameDegreeFillAmplitudes γ (ε n) τ) lam φ T)
      (sameDegreeFillAmplitudes γ (ε n) τ) lam (φ T) dφ)
      atTop (𝓝 (sourceGaussianPopulationReaction η
        (sourcePopulationFactor η γ lam φ T) γ lam (φ T) dφ)) := by
  have hcoord : ∀ s l r, LipschitzWith (B s l) (fun x => dφ s l x (Pi.single r 1)) := by
    intro s l r
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (dφ s l x (Pi.single r 1)) (dφ s l y (Pi.single r 1)) =
          ‖(dφ s l x-dφ s l y) (Pi.single r 1)‖ := by
        rw [dist_eq_norm, ContinuousLinearMap.sub_apply]
      _ ≤ ‖dφ s l x-dφ s l y‖ := by
        simpa only [Pi.norm_single, norm_one, mul_one] using
          (dφ s l x-dφ s l y).le_opNorm (Pi.single r (1 : ℝ))
      _ ≤ (B s l : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using (hd s l).dist_le_mul x y
  exact sourcePopulationReaction_tendsto_amplitudes η hη _ γ
    (sameDegreeFillAmplitudes_tendsto γ hγ ε hε τ) lam hlam φ A T hφ dφ
    (fun s l _ => B s l) hcoord

end Population
end AmpLean
