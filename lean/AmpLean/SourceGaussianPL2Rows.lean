import AmpLean.GaussianRowLawConsistency
import AmpLean.SourceGaussianPL2Comparison
import AmpLean.SourcePL2Rows

/-! The preceding PL(2) law gives moment convergence and Gram bounds.
Stein's identity determines the reaction. The field comparison then extends
the row law on the product of the history law and independent Gaussian noise,
including the new covariance and its old marginal. `SourceCausalGaussianStep`
applies the result to the actual causal history. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1500000

theorem finite_source_gaussian_pl2_row_step
    {Θ D : ℕ → Type*} {R S : Type*} {C : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Nonempty S]
    [∀ s, Fintype (C s)]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → EuclideanSpace ℝ (C s ⊕ R))
    (hH : ∀ s n i, Measurable (fun θ => H s n θ i))
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (L : S → Matrix R R ℝ)
    (he : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (euclideanGaussianRowLaw (η s) (L s)))
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (dφ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (A B : S → Option R → ℝ≥0)
    (hφ : ∀ s l, LipschitzWith (A s l) (φ s l)) (hdm : ∀ s l, Measurable (dφ s l))
    (hd : ∀ s l e w, HasFDerivAt (fun v => φ s l (euclideanHistoryEquiv (C s) R (e,v)))
      (dφ s l (euclideanHistoryEquiv (C s) R (e,w))) w)
    (hb : ∀ s l x, ‖dφ s l x‖₊ ≤ B s l)
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) l, F n θ i l = φ s l (H s n θ i))
    (hW : ∀ s n θ (i : {i : D n // σ n i = s}) r, W n θ i r = H s n θ i (Sum.inr r))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hP : ∀ s, Matrix.PosDef (fun t u =>
      ∫ x, φ s t x*φ s u x ∂euclideanGaussianRowLaw (η s) (L s)))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax)
    (hcov : ∀ s, L s*(L s).transpose = sourceMomentKernel γ
      (fun t u v => lam v * ∫ x, φ v t x*φ v u x ∂euclideanGaussianRowLaw (η v) (L v)) s)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    let Q : Option R → Option R → S → ℝ :=
      fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂euclideanGaussianRowLaw (η s) (L s)
    let j : S → Option R → R → ℝ :=
      fun s l r => ∫ x, dφ s l x (Pi.single r 1) ∂euclideanGaussianRowLaw (η s) (L s)
    let X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ := fun n z =>
      sourceNormalizedFieldSample (σ n)
        (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
        (sourceCorrectedMean (σ n) (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1)
          (sourcePopulationReaction γ lam Q j)) z.2
    ∃ Lnext : S → Matrix (Option R) (Option R) ℝ, ∀ s,
      Lnext s * (Lnext s).transpose = sourceFullMomentKernel γ Q s ∧
      (euclideanGaussianRowLaw (η s) (Lnext s)).map
          (euclideanHistoryRestrict (C s) R (Option R) some) =
        euclideanGaussianRowLaw (η s) (L s) ∧
      PseudoLipschitzTwoRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
        (fun n z (i : {i : D n // σ n i = s}) => euclideanHistoryEquiv (C s) (Option R)
          (appendHistoryRow ((euclideanHistoryEquiv (C s) R).symm (H s n z.1 i),
            Real.sqrt (Fintype.card (D n)) * X n z i)))
        (euclideanGaussianRowLaw (η s) (Lnext s)) := by
  classical
  dsimp only
  letI : ∀ n, Nonempty (D n) := fun n => by
    let s : S := Classical.choice inferInstance
    let i : {i : D n // σ n i = s} := Classical.choice inferInstance
    exact ⟨i.val⟩
  let Q : Option R → Option R → S → ℝ :=
    fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂euclideanGaussianRowLaw (η s) (L s)
  have hK := source_kernels_posDef_of_pl2 (by omega : 2 ≤ p) ν σ H
    (fun s => euclideanGaussianRowLaw (η s) (L s)) hrow φ A hφ F hF
    lam hlam hprop hP γ γmin γmax hmin hγ
  let hG : ∀ s, (sourceFullMomentKernel γ Q s).PosSemidef := fun s => (hK s).1.posSemidef
  have hFm : ∀ n, Measurable (F n) := by
    intro n
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro l
    have heq : (fun θ => F n θ i l) =
        (fun θ => φ (σ n i) l (H (σ n i) n θ ⟨i, rfl⟩)) := by
      funext θ
      exact hF (σ n i) n θ ⟨i, rfl⟩ l
    rw [heq]
    exact (hφ (σ n i) l).continuous.measurable.comp (hH (σ n i) n ⟨i, rfl⟩)
  have herr := finite_source_step_of_gaussian_pl2 hp ν σ H η L he hrow φ dφ A B
    hφ hdm hd hb F hFm W hF hW lam hlam hprop hP γ γmin γmax hmin hγ hcov hdim
  refine ⟨fun s => (hG s).sqrt, ?_⟩
  intro s
  have hc : (hG s).sqrt * (hG s).sqrt.transpose = sourceFullMomentKernel γ Q s := by
    have ht : (hG s).sqrt.transpose = (hG s).sqrt := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose, star_trivial] using
        (hG s).posSemidef_sqrt.isHermitian
    rw [ht, (hG s).sqrt_mul_self]
  refine ⟨hc, ?_, ?_⟩
  · apply euclideanGaussianRowLaw_old_marginal
    intro r t
    rw [hc, hcov s]
    rfl
  · let Hplain : (n : ℕ) → Θ n → {i : D n // σ n i = s} →
        (C s → ℝ) × (R → ℝ) :=
      fun n θ i => (euclideanHistoryEquiv (C s) R).symm (H s n θ i)
    have hHp : ∀ n i, Measurable (fun θ => Hplain n θ i) :=
      fun n i => (euclideanHistoryEquiv (C s) R).symm.continuous.measurable.comp (hH s n i)
    have hWp : ∀ n θ (i : {i : D n // σ n i = s}) r,
        W n θ i r = (Hplain n θ i).2 r := by
      intro n θ i r
      change W n θ i r = H s n θ i (Sum.inr r)
      exact hW s n θ i r
    have hcanonical := hrow s
    rw [euclideanGaussianRowLaw_eq_sqrt (η s) (L s) (sourceMomentKernel γ Q s)
      (sourceMomentKernel_posSemidef γ Q s (hG s)) (hcov s)] at hcanonical
    have hplain : PseudoLipschitzTwoRowLimit ν
        (fun n θ i => euclideanHistoryEquiv (C s) R (Hplain n θ i))
        (euclideanGaussianRowLaw (η s) (sourceMomentKernel_posSemidef γ Q s (hG s)).sqrt) := by
      simpa only [Hplain, ContinuousLinearEquiv.apply_symm_apply] using hcanonical
    exact source_species_pl2_row_step ν σ s (η s) (he s) γ Q (hG s) (hK s).2.isUnit
      Hplain hHp hplain W hWp (lam s) (hlam s) (hprop s) hdim _ herr

end AmpLean
