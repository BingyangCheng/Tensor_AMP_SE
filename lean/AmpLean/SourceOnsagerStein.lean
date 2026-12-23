import AmpLean.SourceOnsagerContinuity
import AmpLean.GaussianHistoryStein

/-! Identification of the source reaction coefficients from the Gaussian
history/covariate law. The Stein equality is proved, while convergence of
empirical query and field moments remains a separate induction premise. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 800000
section OnsagerStein
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
variable {E : S → Type*} [∀ s, MeasurableSpace (E s)]

noncomputable def sourceGaussianFieldCross (η : (s : S) → Measure (E s))
    (K : S → Matrix R R ℝ) (hK : ∀ s, (K s).PosDef) (lam : S → ℝ)
    (φ : (s : S) → Option R → E s → (R → ℝ) → ℝ) : S → Option R → R → ℝ :=
  fun s l a => lam s * ∫ z : E s × (R → ℝ),
    (hK s).posSemidef.sqrt.mulVec z.2 a *
      φ s l z.1 ((hK s).posSemidef.sqrt.mulVec z.2)
    ∂(η s).prod (standardGaussianVector R)

noncomputable def sourceGaussianDerivative (η : (s : S) → Measure (E s))
    (K : S → Matrix R R ℝ) (hK : ∀ s, (K s).PosDef)
    (dφ : (s : S) → Option R → E s → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) :
    S → Option R → R → ℝ :=
  fun s l r => ∫ z : E s × (R → ℝ),
    dφ s l z.1 ((hK s).posSemidef.sqrt.mulVec z.2) (Pi.single r 1)
    ∂(η s).prod (standardGaussianVector R)

theorem sourceGaussianFieldCross_regression
    (η : (s : S) → Measure (E s)) [∀ s, IsProbabilityMeasure (η s)]
    (K : S → Matrix R R ℝ) (hK : ∀ s, (K s).PosDef) (lam : S → ℝ)
    (φ : (s : S) → Option R → E s → (R → ℝ) → ℝ)
    (dφ : (s : S) → Option R → E s → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => φ s l z.1 z.2))
    (hdm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => dφ s l z.1 z.2))
    (hd : ∀ s l e w, HasFDerivAt (φ s l e) (dφ s l e w) w)
    (hb : ∀ s l e w, ‖dφ s l e w‖₊ ≤ C)
    (hzero : ∀ s l, MemLp (fun e => φ s l e 0) 2 (η s)) (s : S) (l : Option R) (r : R) :
    (K s)⁻¹.mulVec (sourceGaussianFieldCross η K hK lam φ s l) r =
      lam s * sourceGaussianDerivative η K hK dφ s l r := by
  have he := congrFun (gaussian_history_stein_regression (η s) (K s) (hK s)
    (φ s l) (dφ s l) (hm s l) (hdm s l) (hd s l) (hb s l) (hzero s l)) r
  unfold sourceGaussianFieldCross sourceGaussianDerivative
  rw [← he]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem sourceMomentReaction_gaussian_population {p : ℕ}
    (η : (s : S) → Measure (E s)) [∀ s, IsProbabilityMeasure (η s)]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hK : ∀ s, (sourceMomentKernel γ Q s).PosDef) (lam : S → ℝ)
    (φ : (s : S) → Option R → E s → (R → ℝ) → ℝ)
    (dφ : (s : S) → Option R → E s → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => φ s l z.1 z.2))
    (hdm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => dφ s l z.1 z.2))
    (hd : ∀ s l e w, HasFDerivAt (φ s l e) (dφ s l e w) w)
    (hb : ∀ s l e w, ‖dφ s l e w‖₊ ≤ C)
    (hzero : ∀ s l, MemLp (fun e => φ s l e 0) 2 (η s)) :
    sourceMomentReaction γ Q (sourceGaussianFieldCross η (sourceMomentKernel γ Q) hK lam φ) =
      sourcePopulationReaction γ lam Q (sourceGaussianDerivative η (sourceMomentKernel γ Q) hK dφ) := by
  apply sourceMomentReaction_eq_population
  exact sourceGaussianFieldCross_regression η _ hK lam φ dφ hm hdm hd hb hzero

theorem sourceMomentReaction_gaussian_probability_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {p : ℕ}
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Zn : (n : ℕ) → Ω n → (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ))
    (η : (s : S) → Measure (E s)) [∀ s, IsProbabilityMeasure (η s)]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hK : ∀ s, (sourceMomentKernel γ Q s).PosDef) (lam : S → ℝ)
    (φ : (s : S) → Option R → E s → (R → ℝ) → ℝ)
    (dφ : (s : S) → Option R → E s → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hZ : ProbabilityLimit μ Zn
      (Q,sourceGaussianFieldCross η (sourceMomentKernel γ Q) hK lam φ))
    (hm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => φ s l z.1 z.2))
    (hdm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => dφ s l z.1 z.2))
    (hd : ∀ s l e w, HasFDerivAt (φ s l e) (dφ s l e w) w)
    (hb : ∀ s l e w, ‖dφ s l e w‖₊ ≤ C)
    (hzero : ∀ s l, MemLp (fun e => φ s l e 0) 2 (η s)) :
    ProbabilityLimit μ (fun n ω => sourceMomentReaction γ (Zn n ω).1 (Zn n ω).2)
      (sourcePopulationReaction γ lam Q (sourceGaussianDerivative η (sourceMomentKernel γ Q) hK dφ)) := by
  rw [← sourceMomentReaction_gaussian_population η γ Q hK lam φ dφ hm hdm hd hb hzero]
  exact sourceMomentReaction_probability_limit μ Zn Q _ hZ γ (fun s => (hK s).isUnit)

/-- A query that reads only the selected past coordinates contributes no
Onsager coefficient through an unused (in particular, future) coordinate. -/
theorem sourceGaussianDerivative_unused
    (η : (s : S) → Measure (E s)) (K : S → Matrix R R ℝ) (hK : ∀ s, (K s).PosDef)
    (dφ : (s : S) → Option R → E s → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ)
    (s : S) (l : Option R) {T : Type*} (κ : T → R)
    (f : E s → (T → ℝ) → ℝ)
    (hd : ∀ e w, HasFDerivAt (fun v : R → ℝ => f e (v ∘ κ)) (dφ s l e w) w)
    (r : R) (hr : ∀ a, κ a ≠ r) :
    sourceGaussianDerivative η K hK dφ s l r = 0 := by
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall (fun z =>
    gaussian_history_unused_derivative κ (f z.1) (dφ s l z.1) (hd z.1) r hr _)

/-- Weighted-overlap Hessians give the derivatives in the manuscript's
within-species overlap coordinates, including the species proportion. -/
theorem sourcePopulationReaction_scaled_derivative {p : ℕ} (γ : (Fin p → S) → ℝ)
    (lam : S → ℝ) (Q : Option R → Option R → S → ℝ)
    (j : S → Option R → R → ℝ) (l : Option R) (r : R) (s : S) :
    sourcePopulationReaction γ lam (fun l r v => lam v * Q l r v) j l r s =
      ∑ v : S, deriv (fun t : ℝ => speciesCovarianceGradient γ
        (fun u => lam u * (Q l (some r) u + t * (if u = v then 1 else 0))) s) 0 * j v l r := by
  unfold sourcePopulationReaction
  apply Finset.sum_congr rfl
  intro v hv
  rw [(speciesScaledGradient_derivative γ lam (Q l (some r)) s v).deriv]

end OnsagerStein
end AmpLean
