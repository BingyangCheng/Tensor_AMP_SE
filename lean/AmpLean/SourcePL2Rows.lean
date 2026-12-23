import AmpLean.GaussianEuclideanRows
import AmpLean.ProbabilityHistoryLift

/-! The complete covariate/field row has a PL(2) one-step update. Its old
field moments are consequences of the old PL(2) row law, not extra inputs.
The source L2 comparison and the chronological path transfer are separate. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem source_old_field_moments_of_pl2 {Θ D : ℕ → Type*} {C R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype C] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S)
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (H : (n : ℕ) → Θ n → {i : D n // σ n i = s} → (C → ℝ) × (R → ℝ))
    (hrow : PseudoLipschitzTwoRowLimit ν
      (fun n θ i => euclideanHistoryEquiv C R (H n θ i))
      (euclideanGaussianRowLaw η (sourceMomentKernel_posSemidef γ Q s hG).sqrt))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hW : ∀ n θ (i : {i : D n // σ n i = s}) r, W n θ i r = (H n θ i).2 r) :
    ProbabilityLimit ν (fun n θ r t => finiteRowAverage
      (fun i : {i : D n // σ n i = s} => W n θ i r * W n θ i t))
      (fun r t => sourceMomentKernel γ Q s r t) := by
  let hOld := sourceMomentKernel_posSemidef γ Q s hG
  have ht : hOld.sqrt.transpose = hOld.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
      hOld.posSemidef_sqrt.isHermitian
  apply probabilityLimit_pi (R := R) (E := R → ℝ)
  intro r
  apply probabilityLimit_pi (R := R) (E := ℝ)
  intro t
  have h := hrow (fun x => x (Sum.inr r) * x (Sum.inr t)) 1
    (pseudoLipschitzTwo_coordinate_product (Sum.inr r) (Sum.inr t))
  rw [euclideanGaussianRowLaw_field_moment, ht, hOld.sqrt_mul_self] at h
  simpa only [hW] using h

theorem source_species_pl2_row_step {Θ D : ℕ → Type*} {C R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype C] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] {p : ℕ}
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (he : Integrable (fun e : C → ℝ => ∑ c, (e c)^2) η)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s))
    (H : (n : ℕ) → Θ n → {i : D n // σ n i = s} → (C → ℝ) × (R → ℝ))
    (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (hrow : PseudoLipschitzTwoRowLimit ν
      (fun n θ i => euclideanHistoryEquiv C R (H n θ i))
      (euclideanGaussianRowLaw η (sourceMomentKernel_posSemidef γ Q s hG).sqrt))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hW : ∀ n θ (i : {i : D n // σ n i = s}) r, W n θ i r = (H n θ i).2 r)
    (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i - normalizedAffineSample
        (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
        (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0) :
    PseudoLipschitzTwoRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z (i : {i : D n // σ n i = s}) => euclideanHistoryEquiv C (Option R)
        (appendHistoryRow (H n z.1 i, Real.sqrt (Fintype.card (D n)) * X n z i)))
      (euclideanGaussianRowLaw η hG.sqrt) := by
  let hOld := sourceMomentKernel_posSemidef γ Q s hG
  have ht (A : Matrix (Option R) (Option R) ℝ) (hA : A.PosSemidef) :
      hA.sqrt * hA.sqrt.transpose = A := by
    have hs : hA.sqrt.transpose = hA.sqrt := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
        hA.posSemidef_sqrt.isHermitian
    rw [hs, hA.sqrt_mul_self]
  have hto : hOld.sqrt * hOld.sqrt.transpose = sourceMomentKernel γ Q s := by
    have hs : hOld.sqrt.transpose = hOld.sqrt := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
        hOld.posSemidef_sqrt.isHermitian
    rw [hs, hOld.sqrt_mul_self]
  have hC := source_old_field_moments_of_pl2 ν σ s η γ Q hG H hrow W hW
  have hWm : ∀ n (i : {i : D n // σ n i = s}) r, Measurable (fun θ => W n θ i r) := by
    intro n i r
    simpa only [hW] using (measurable_pi_apply r).comp (measurable_snd.comp (hH n i))
  have hBL := PseudoLipschitzTwoRowLimit.boundedLipschitz _ _ _ hrow
  rw [euclideanGaussianRowLaw_eq_product_map] at hBL
  have hPlain := (boundedLipschitzRowLimit_euclideanHistory_iff ν H _).mp hBL
  have hNext := source_species_identified_row_limit ν σ s η γ Q hG hK H hH hPlain
    W hW lam hlam hprop hdim X herr
  have hNextEuclidean := (boundedLipschitzRowLimit_euclideanHistory_iff _ _ _).mpr hNext
  rw [← euclideanGaussianRowLaw_eq_product_map] at hNextEuclidean
  have hnew := (source_species_identified_moment_limits ν σ s γ Q hG hK W hWm hC
    lam hlam hprop hdim X herr).1
  have hold := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) _ _
    (hrow _ 1 pseudoLipschitzTwo_norm_sq)
  have henergy := probabilityLimit_continuousAt _ _ _
    (probabilityLimit_prod _ _ _ _ _ hold hnew) (fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  have htarget : (∫ x, ‖x‖^2 ∂euclideanGaussianRowLaw η hG.sqrt) =
      (∫ x, ‖x‖^2 ∂euclideanGaussianRowLaw η hOld.sqrt) +
        speciesCovarianceGradient γ (Q none none) s := by
    rw [euclideanGaussianRowLaw_norm_sq_integral η hG.sqrt he,
      euclideanGaussianRowLaw_norm_sq_integral η hOld.sqrt he, ht _ hG, hto]
    simp only [Fintype.sum_option, sourceFullMomentKernel, sourceMomentKernel]
    ring
  letI : IsProbabilityMeasure (euclideanGaussianRowLaw η hG.sqrt) :=
    isProbabilityMeasure_map (measurable_euclideanGaussianRow hG.sqrt).aemeasurable
  apply boundedLipschitzRowLimit_pseudoLipschitzTwo _ _ _ hNextEuclidean
    (euclideanGaussianRowLaw_norm_sq_integrable η hG.sqrt he)
  rw [htarget]
  simpa only [euclideanHistoryEquiv_append_norm_sq, finiteRowAverage,
    Finset.sum_add_distrib, mul_add] using henergy

end AmpLean
