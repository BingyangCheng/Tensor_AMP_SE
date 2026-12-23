import AmpLean.SourceMomentContinuity

/-! The actual finite-rank response term expressed through query/field cross
moments. `none` is the new query; `some r` indexes the past. The population
reaction is distinct from the finite-system coefficients. -/

namespace AmpLean
set_option maxHeartbeats 800000
section OnsagerAlgebra
variable {D R S : Type*} [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourceFieldCross (σ : D → S) (q : Option R → D → ℝ)
    (w : R × D → ℝ) : S → Option R → R → ℝ :=
  fun s l a => speciesInner σ s (q l) (fun i => w (a,i))

noncomputable def sourceMomentReaction {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (l : Option R) (r : R) (s : S) : ℝ :=
  ∑ v : S, speciesCovarianceHessian γ (Q l (some r)) s v *
    ((sourceMomentKernel γ Q v)⁻¹.mulVec (C v l)) r

noncomputable def sourcePopulationReaction {p : ℕ} (γ : (Fin p → S) → ℝ)
    (lam : S → ℝ) (Q : Option R → Option R → S → ℝ)
    (j : S → Option R → R → ℝ) (l : Option R) (r : R) (s : S) : ℝ :=
  ∑ v : S, lam v * speciesCovarianceHessian γ (Q l (some r)) s v * j v l r

noncomputable def sourceReactionVector (σ : D → S) (q : Option R → D → ℝ)
    (b : Option R → R → S → ℝ) : Option R → D → ℝ :=
  fun l i => ∑ r : R, q (some r) i * b l r (σ i)

noncomputable def sourceCrossPast {p : ℕ} (q : Option R → D → ℝ)
    (γ : (Fin p → D) → ℝ) : Matrix (Option R × D) (R × D) ℝ :=
  (sourceCrossCovariance q γ).submatrix id (fun ri => (some ri.1,ri.2))

theorem speciesBlock_isUnit (σ : D → S) (K : S → Matrix R R ℝ)
    (hK : ∀ s, IsUnit (K s)) : IsUnit (speciesBlock σ K) := by
  have he : speciesBlock σ K * speciesBlock σ (fun s => (K s)⁻¹) = 1 := by
    rw [speciesBlock_mul]
    have hk : (fun s => K s * (K s)⁻¹) = fun _ => (1 : Matrix R R ℝ) := by
      funext s
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hK s))
    rw [hk, speciesBlock_one]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_of_mul_eq_one _ (speciesBlock σ (fun s => (K s)⁻¹)).det
  simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det he

theorem speciesInner_speciesBlock_mulVec (σ : D → S) (K : S → Matrix R R ℝ)
    (x : D → ℝ) (w : R × D → ℝ) (s : S) (r : R) :
    speciesInner σ s x (fun i => (speciesBlock σ K).mulVec w (r,i)) =
      (K s).mulVec (fun a => speciesInner σ s x (fun i => w (a,i))) r := by
  simp_rw [speciesBlock_mulVec]
  simp only [speciesInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hs : σ i = s
  · simp only [hs, ite_true]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · simp [hs]

theorem source_preconditioned_field_cross {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s)) (s : S) (l : Option R) (r : R) :
    speciesInner σ s (q l) (fun i =>
      (sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec w (r,i)) =
      (sourceHistoryKernel σ q γ s)⁻¹.mulVec (sourceFieldCross σ q w s l) r := by
  rw [sourceOldDiagonal_speciesBlock, speciesBlock_inverse σ _ (fun i => hK (σ i))]
  exact speciesInner_speciesBlock_mulVec σ _ (q l) w s r

theorem sourceCrossPast_apply {p : ℕ} (σ : D → S) (q : Option R → D → ℝ)
    (γ : (Fin p → S) → ℝ) (l : Option R) (r : R) (i j : D) :
    sourceCrossPast q (fun u => γ (σ ∘ u)) (l,i) (r,j) =
      q (some r) i * q l j *
        speciesCovarianceHessian γ (speciesQueryOverlap σ q l (some r)) (σ i) (σ j) :=
  sourceCrossCovariance_species_apply σ q γ l (some r) i j

theorem sourceCrossPast_old {p : ℕ} (σ : D → S) (q : Option R → D → ℝ)
    (γ : (Fin p → S) → ℝ) (l r : R) (i j : D) :
    sourceCrossPast q (fun u => γ (σ ∘ u)) (some l,i) (r,j) =
      sourceCrossCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)) (l,i) (r,j) := by
  rw [sourceCrossPast_apply, sourceCrossCovariance_species_apply]
  rfl

theorem sourceCrossPast_mulVec {p : ℕ} (σ : D → S) (q : Option R → D → ℝ)
    (γ : (Fin p → S) → ℝ) (z : R × D → ℝ) (l : Option R) (i : D) :
    (sourceCrossPast q (fun u => γ (σ ∘ u))).mulVec z (l,i) =
      ∑ r : R, q (some r) i * ∑ v : S,
        speciesCovarianceHessian γ (speciesQueryOverlap σ q l (some r)) (σ i) v *
          speciesInner σ v (q l) (fun j => z (r,j)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sourceCrossPast_apply]
  apply Finset.sum_congr rfl
  intro r hr
  have h := species_weighted_sum σ
    (fun v => speciesCovarianceHessian γ (speciesQueryOverlap σ q l (some r)) (σ i) v)
    (q l) (fun j => z (r,j))
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem sourceCrossPast_preconditioned {p : ℕ} (σ : D → S)
    (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) (w : R × D → ℝ)
    (hK : ∀ s, IsUnit (sourceHistoryKernel σ q γ s)) (l : Option R) (i : D) :
    (sourceCrossPast q (fun u => γ (σ ∘ u))).mulVec
      ((sourceDiagonalCovariance (fun a => q (some a)) (fun u => γ (σ ∘ u)))⁻¹.mulVec w) (l,i) =
      sourceReactionVector σ q
        (sourceMomentReaction γ (speciesQueryOverlap σ q) (sourceFieldCross σ q w)) l i := by
  rw [sourceCrossPast_mulVec]
  simp only [source_preconditioned_field_cross σ q γ w hK,
    sourceReactionVector, sourceMomentReaction, sourceHistoryKernel_eq_moments]

theorem sourceMomentReaction_eq_population {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (lam : S → ℝ) (j : S → Option R → R → ℝ)
    (hStein : ∀ v l r, (sourceMomentKernel γ Q v)⁻¹.mulVec (C v l) r = lam v * j v l r) :
    sourceMomentReaction γ Q C = sourcePopulationReaction γ lam Q j := by
  funext l r s
  unfold sourceMomentReaction sourcePopulationReaction
  apply Finset.sum_congr rfl
  intro v hv
  rw [hStein]
  ring

theorem sourceFieldCross_normalized (σ : D → S)
    (F : Matrix D (Option R) ℝ) (W : Matrix D R ℝ)
    (s : S) (hs : 0 < sourceSpeciesSize σ s) (l : Option R) (a : R) :
    sourceFieldCross σ (fun l i => normalizedQueryMatrix F i l)
      (fun ai => normalizedQueryMatrix W ai.2 ai.1) s l a =
      sourceSpeciesProportion σ s * ((sourceSpeciesSize σ s : ℝ)⁻¹ *
        speciesInner σ s (fun i => F i l) (fun i => W i a)) := by
  have hs0 : (sourceSpeciesSize σ s : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  simp only [sourceFieldCross, normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [speciesInner_scale, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold sourceSpeciesProportion
  simp only [div_eq_mul_inv]
  calc
    _ = ((sourceSpeciesSize σ s : ℝ) * (sourceSpeciesSize σ s : ℝ)⁻¹) *
        ((Fintype.card D : ℝ)⁻¹ *
          speciesInner σ s (fun i => F i l) (fun i => W i a)) := by
      rw [mul_inv_cancel₀ hs0, one_mul]
    _ = _ := by ring

end OnsagerAlgebra
end AmpLean
