import AmpLean.GaussianEuclideanStein
import AmpLean.SourcePL2Comparison

/-! A nondegenerate source comparison driven by the old Gaussian PL(2)
row law. Query moments, Gram events, field-kernel inverses and the reaction
identity are derived inside the proof. Covariance consistency of the old
population history is explicit; chronological path transfer is separate. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem finite_source_step_of_gaussian_pl2
    {Θ D : ℕ → Type*} {R S : Type*} {C : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Nonempty S]
    [∀ s, Fintype (C s)]
    {p : ℕ} (hp : 3 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → EuclideanSpace ℝ (C s ⊕ R))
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
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ) (hFm : ∀ n, Measurable (F n))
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
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n))) (fun n z =>
      ∑ i, (sourceNormalizedFieldSample (σ n)
        (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
        (sourceCorrectedMean (σ n) (fun l i => normalizedQueryMatrix (F n z.1) i l) γ
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1)
          (sourcePopulationReaction γ lam Q j)) z.2 i -
        normalizedAffineSample
          (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
            (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
          (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0 := by
  dsimp only
  have hK := source_kernels_posDef_of_pl2 (by omega : 2 ≤ p) ν σ H
    (fun s => euclideanGaussianRowLaw (η s) (L s)) hrow φ A hφ F hF
    lam hlam hprop hP γ γmin γmax hmin hγ
  have hident := sourceMomentReaction_euclidean_gaussian η L he γ _ hcov
    (fun s => (hK s).2.isUnit) lam φ dφ A B hφ hdm hd hb
  exact finite_source_step_of_pl2 hp ν σ H (fun s => euclideanGaussianRowLaw (η s) (L s))
    hrow φ (fun _ r x => x (Sum.inr r)) A (fun _ _ => 1) hφ
    (fun _ r => euclidean_coordinate_lipschitz (Sum.inr r))
    F hFm W hF hW lam hlam hprop hP γ γmin γmax hmin hγ _ hident hdim

end AmpLean
