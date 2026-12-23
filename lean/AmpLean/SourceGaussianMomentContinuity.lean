import AmpLean.GaussianMomentContinuity
import AmpLean.SourceReactionPrefix

/-! Continuity of the source's weighted query moments and population reaction
table under amplitude and Gaussian-factor perturbations. The formulas are
the actual covariance polynomial and expected row derivatives; no history
Gram inverse is used. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1500000

theorem continuous_sourceFullMomentKernel_joint {R S : Type*}
    [Fintype S] [DecidableEq S] {p : ℕ} (s : S) :
    Continuous (fun z : ((Fin p → S) → ℝ) × (Option R → Option R → S → ℝ) =>
      sourceFullMomentKernel z.1 z.2 s) := by
  unfold sourceFullMomentKernel speciesCovarianceGradient
  fun_prop

theorem continuous_sourcePopulationReaction_joint {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ} (lam : S → ℝ) :
    Continuous (fun z : ((Fin p → S) → ℝ) ×
      ((Option R → Option R → S → ℝ) × (S → Option R → R → ℝ)) =>
      sourcePopulationReaction z.1 lam z.2.1 z.2.2) := by
  unfold sourcePopulationReaction speciesCovarianceHessian
  fun_prop

section Rows
variable {R D S : Type*} {C : S → Type*}
    [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    [Fintype S] [DecidableEq S] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ c, (e c)^2) (η s))
    (Lseq : ℕ → S → Matrix R D ℝ) (L : S → Matrix R D ℝ)
    (hL : ∀ s, Tendsto (fun n => Lseq n s) atTop (𝓝 (L s)))

include hη hL

omit [DecidableEq R] [Fintype S] [DecidableEq S] in
theorem sourceGaussianQueryOverlap_tendsto {J : Type*} (lam : S → ℝ)
    (φ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (A : S → J → ℝ≥0) (hφ : ∀ s l, LipschitzWith (A s l) (φ s l)) :
    Tendsto (fun n => sourceGaussianQueryOverlap η (Lseq n) lam φ)
      atTop (𝓝 (sourceGaussianQueryOverlap η L lam φ)) := by
  apply tendsto_pi_nhds.mpr
  intro l
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro s
  exact (gaussianHistory_tendsto_lipschitz_product (η s) (hη s)
    (fun n => Lseq n s) (L s) (hL s) (φ s l) (φ s k) (A s l) (A s k)
    (hφ s l) (hφ s k)).const_mul (lam s)

omit [Fintype S] [DecidableEq S] in
theorem sourceGaussianQueryDerivative_tendsto {J : Type*}
    (dφ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (B : S → J → R → ℝ≥0)
    (hd : ∀ s l r, LipschitzWith (B s l r) (fun x => dφ s l x (Pi.single r 1))) :
    Tendsto (fun n => sourceGaussianQueryDerivative η (Lseq n) dφ)
      atTop (𝓝 (sourceGaussianQueryDerivative η L dφ)) := by
  apply tendsto_pi_nhds.mpr
  intro s
  apply tendsto_pi_nhds.mpr
  intro l
  apply tendsto_pi_nhds.mpr
  intro r
  exact gaussianHistory_tendsto_tests (η s) (hη s) (fun n => Lseq n s) (L s) (hL s)
    (fun x => dφ s l x (Pi.single r 1)) (B s l r) (lipschitz_pseudoLipschitzTwo (hd s l r))

theorem sourceGaussianPopulationReaction_tendsto {p : ℕ}
    (γseq : ℕ → (Fin p → S) → ℝ) (γ : (Fin p → S) → ℝ)
    (hγ : Tendsto γseq atTop (𝓝 γ)) (lam : S → ℝ)
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (dφ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (A : S → Option R → ℝ≥0) (B : S → Option R → R → ℝ≥0)
    (hφ : ∀ s l, LipschitzWith (A s l) (φ s l))
    (hd : ∀ s l r, LipschitzWith (B s l r) (fun x => dφ s l x (Pi.single r 1))) :
    Tendsto (fun n => sourceGaussianPopulationReaction η (Lseq n) (γseq n) lam φ dφ)
      atTop (𝓝 (sourceGaussianPopulationReaction η L γ lam φ dφ)) := by
  let Qn := fun n => sourceGaussianQueryOverlap η (Lseq n) lam φ
  let Q := sourceGaussianQueryOverlap η L lam φ
  let jn := fun n => sourceGaussianQueryDerivative η (Lseq n) dφ
  let j := sourceGaussianQueryDerivative η L dφ
  have hQ : Tendsto Qn atTop (𝓝 Q) := sourceGaussianQueryOverlap_tendsto η hη Lseq L hL lam φ A hφ
  have hj : Tendsto jn atTop (𝓝 j) := sourceGaussianQueryDerivative_tendsto η hη Lseq L hL dφ B hd
  have hZ : Tendsto (fun n => (γseq n,(Qn n,jn n))) atTop (𝓝 (γ,(Q,j))) :=
    hγ.prodMk_nhds (hQ.prodMk_nhds hj)
  change Tendsto (fun n => sourcePopulationReaction (γseq n) lam (Qn n) (jn n))
    atTop (𝓝 (sourcePopulationReaction γ lam Q j))
  have hmap := (continuous_sourcePopulationReaction_joint (R := R) (p := p) lam).tendsto (γ,(Q,j))
  have hout := hmap.comp hZ
  exact hout

end Rows
end AmpLean
