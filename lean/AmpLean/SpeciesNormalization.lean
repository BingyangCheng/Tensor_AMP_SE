import AmpLean.SpeciesCovariance
import AmpLean.SourceDiagonalBounds

/-! Finite species proportions and within-species overlap normalization.
The weighted-overlap kernels agree with the manuscript's scaled polynomial
derivatives; no limiting proportions are substituted into finite identities. -/

namespace AmpLean
section SpeciesNormalization
variable {D R S : Type*} [Fintype D] [DecidableEq D] [Fintype R]
  [Fintype S] [DecidableEq S]

noncomputable def sourceSpeciesSize (σ : D → S) (s : S) : ℕ :=
  (Finset.univ.filter (fun i => σ i = s)).card

noncomputable def sourceSpeciesProportion (σ : D → S) (s : S) : ℝ :=
  (sourceSpeciesSize σ s : ℝ) / Fintype.card D

noncomputable def finiteSpeciesOverlap (σ : D → S) (F : Matrix D R ℝ)
    (r t : R) (s : S) : ℝ :=
  (sourceSpeciesSize σ s : ℝ)⁻¹ * speciesInner σ s (fun i => F i r) (fun i => F i t)

theorem speciesInner_scale (σ : D → S) (s : S) (x y : D → ℝ) (c : ℝ) :
    speciesInner σ s (fun i => c * x i) (fun i => c * y i) =
      c^2 * speciesInner σ s x y := by
  simp only [speciesInner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : σ i = s <;> simp [h] <;> ring

theorem speciesQueryOverlap_normalized (σ : D → S) (F : Matrix D R ℝ)
    (r t : R) (s : S) (hs : 0 < sourceSpeciesSize σ s) :
    speciesQueryOverlap σ (fun r i => normalizedQueryMatrix F i r) r t s =
      sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s := by
  have hs0 : (sourceSpeciesSize σ s : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  have he : (Real.sqrt (Fintype.card D : ℝ))^2 = Fintype.card D :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [speciesQueryOverlap, normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [speciesInner_scale, inv_pow, he]
  unfold sourceSpeciesProportion finiteSpeciesOverlap
  simp only [div_eq_mul_inv]
  calc
    _ = ((sourceSpeciesSize σ s : ℝ) * (sourceSpeciesSize σ s : ℝ)⁻¹) *
        ((Fintype.card D : ℝ)⁻¹ * speciesInner σ s (fun i => F i r) (fun i => F i t)) := by
      rw [mul_inv_cancel₀ hs0, one_mul]
    _ = _ := by ring

theorem finiteSourceResponseCovariance_species {p : ℕ} (σ : D → S)
    (F : Matrix D R ℝ) (γ : (Fin p → S) → ℝ)
    (hs : ∀ s, 0 < sourceSpeciesSize σ s) (r t : R) (i j : D) :
    finiteSourceResponseCovariance F (fun w => γ (σ ∘ w)) (r,i) (t,j) =
      (if i = j then 1 else 0) * speciesCovarianceGradient γ
        (fun s => sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s) (σ i) +
      (F i t * F j r / (Fintype.card D : ℝ)) * speciesCovarianceHessian γ
        (fun s => sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s) (σ i) (σ j) := by
  have hq : speciesQueryOverlap σ (fun r i => normalizedQueryMatrix F i r) r t =
      fun s => sourceSpeciesProportion σ s * finiteSpeciesOverlap σ F r t s := by
    funext s
    exact speciesQueryOverlap_normalized σ F r t s (hs s)
  have he : (Real.sqrt (Fintype.card D : ℝ))^2 = Fintype.card D :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [finiteSourceResponseCovariance, finiteSourceResponse_normalized]
  change sourceResponseCovariance (fun r i => normalizedQueryMatrix F i r)
    (fun w => γ (σ ∘ w)) (r,i) (t,j) = _
  rw [sourceResponseCovariance_species_apply, hq]
  congr 1
  simp only [normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul]
  have hprod : (Real.sqrt (Fintype.card D : ℝ))⁻¹ * F i t *
      ((Real.sqrt (Fintype.card D : ℝ))⁻¹ * F j r) =
      F i t * F j r / (Fintype.card D : ℝ) := by
    calc
      _ = ((Real.sqrt (Fintype.card D : ℝ))^2)⁻¹ * (F i t * F j r) := by
        rw [pow_two, mul_inv]; ring
      _ = _ := by rw [he]; ring
  rw [hprod]

end SpeciesNormalization

section ScaledSpeciesPolynomial
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem speciesScaledPolynomial_derivative {p : ℕ}
    (γ : (Fin p → S) → ℝ) (lam x : S → ℝ) (s : S) :
    HasDerivAt
      (fun t : ℝ => speciesCovariancePolynomial γ (fun v => lam v * (x v + t * (if v = s then 1 else 0))))
      (lam s * speciesCovarianceGradient γ (fun v => lam v * x v) s) 0 := by
  have h := (speciesCovariancePolynomial_derivative γ (fun v => lam v * x v) s).comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).mul_const (lam s)) (by simp)
  simp only [Function.comp_def, id_eq, one_mul] at h
  convert h using 1
  · funext t
    apply congrArg (speciesCovariancePolynomial γ)
    funext v
    by_cases hv : v = s <;> simp [hv] <;> ring
  · ring

theorem speciesScaledPolynomial_normalized_derivative {p : ℕ}
    (γ : (Fin p → S) → ℝ) (lam x : S → ℝ) (s : S) (hs : lam s ≠ 0) :
    (lam s)⁻¹ * deriv
      (fun t : ℝ => speciesCovariancePolynomial γ (fun v => lam v * (x v + t * (if v = s then 1 else 0)))) 0 =
      speciesCovarianceGradient γ (fun v => lam v * x v) s := by
  rw [(speciesScaledPolynomial_derivative γ lam x s).deriv]
  field_simp

theorem speciesScaledGradient_derivative {p : ℕ}
    (γ : (Fin p → S) → ℝ) (lam x : S → ℝ) (s v : S) :
    HasDerivAt
      (fun t : ℝ => speciesCovarianceGradient γ
        (fun u => lam u * (x u + t * (if u = v then 1 else 0))) s)
      (lam v * speciesCovarianceHessian γ (fun u => lam u * x u) s v) 0 := by
  have h := (speciesCovarianceGradient_derivative γ (fun u => lam u * x u) s v).comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).mul_const (lam v)) (by simp)
  simp only [Function.comp_def, id_eq, one_mul] at h
  convert h using 1
  · funext t
    apply congrArg (fun z : S → ℝ => speciesCovarianceGradient γ z s)
    funext u
    by_cases hu : u = v <;> simp [hu] <;> ring
  · ring

end ScaledSpeciesPolynomial
end AmpLean
