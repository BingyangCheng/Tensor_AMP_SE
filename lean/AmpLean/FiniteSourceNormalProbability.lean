import AmpLean.SourceNormalProbability
import AmpLean.SourceOnsagerStein

/-! D.3 supplies the lower covariance bound for the normal-equation transfer.
Only joint moment convergence, population coefficient identification, and the
high-probability validity of the original query-Gram event remain as premises. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 800000

theorem finiteSource_normal_error_probability_limit
    {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] {p : ℕ} (hp : 3 ≤ p)
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S)
    (F : (n : ℕ) → Ω n → Matrix (D n) (Option R) ℝ)
    (W : (n : ℕ) → Ω n → Matrix (D n) R ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l),
       sourceFieldCross (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l)
         (fun li => normalizedQueryMatrix (W n ω) li.2 li.1))) (Q,C))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s))
    (lam : S → ℝ) (j : S → Option R → R → ℝ)
    (hident : sourceMomentReaction γ Q C = sourcePopulationReaction γ lam Q j)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (G : (n : ℕ) → Set (Ω n))
    (hGram : ∀ n ω, ω ∈ G n →
      let A : Matrix (D n) R ℝ := fun i r => F n ω i (some r)
      (((Fintype.card (D n) : ℝ)⁻¹ • (A.transpose * A) - a • 1).PosSemidef ∧
       (b • 1 - (Fintype.card (D n) : ℝ)⁻¹ • (A.transpose * A)).PosSemidef))
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit μ (fun n ω => ∑ li : R × D n,
      (sourceNormalError (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l) γ
        (fun li => normalizedQueryMatrix (W n ω) li.2 li.1)
        (sourcePopulationReaction γ lam Q j) li)^2) 0 := by
  apply sourceNormalError_probability_limit μ σ _ _ Q C hZ γ hK lam j hident
    ((p : ℝ) * γmin^2 * (min 1 (Real.sqrt a))^(2*p) / (max 1 (Real.sqrt b))^2)
    _ G _ hbad
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  · intro n ω hg
    have h := (finiteSourceResponseCovariance_d3_operator_bounds hp
      (fun i r => F n ω i (some r)) a b ha hab
      (hGram n ω hg).1 (hGram n ω hg).2
      (fun u => γ (σ n ∘ u)) γmin γmax hmin (fun u => hγ (σ n ∘ u))).1
    simpa only [finiteSourceResponseCovariance, finiteSourceResponse_normalized,
      sourceResponseCovariance] using h

/-- The coefficient identification is supplied by Gaussian--Stein, rather
than assumed. The empirical moment limit and the good Gram event remain the
explicit induction inputs. -/
theorem finiteSource_gaussian_normal_error_probability_limit
    {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] {p : ℕ} (hp : 3 ≤ p)
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (σ : (n : ℕ) → D n → S)
    (F : (n : ℕ) → Ω n → Matrix (D n) (Option R) ℝ)
    (W : (n : ℕ) → Ω n → Matrix (D n) R ℝ)
    (η : (s : S) → Measure (E s)) [∀ s, IsProbabilityMeasure (η s)]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hK : ∀ s, (sourceMomentKernel γ Q s).PosDef) (lam : S → ℝ)
    (φ : (s : S) → Option R → E s → (R → ℝ) → ℝ)
    (dφ : (s : S) → Option R → E s → (R → ℝ) → (R → ℝ) →L[ℝ] ℝ) {C : ℝ≥0}
    (hm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => φ s l z.1 z.2))
    (hdm : ∀ s l, Measurable (fun z : E s × (R → ℝ) => dφ s l z.1 z.2))
    (hd : ∀ s l e w, HasFDerivAt (φ s l e) (dφ s l e w) w)
    (hb : ∀ s l e w, ‖dφ s l e w‖₊ ≤ C)
    (hzero : ∀ s l, MemLp (fun e => φ s l e 0) 2 (η s))
    (hZ : ProbabilityLimit μ (fun n ω =>
      (speciesQueryOverlap (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l),
       sourceFieldCross (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l)
         (fun li => normalizedQueryMatrix (W n ω) li.2 li.1)))
      (Q,sourceGaussianFieldCross η (sourceMomentKernel γ Q) hK lam φ))
    (γmin γmax : ℝ) (hmin : 0 < γmin) (hγ : ∀ u, γmin ≤ γ u ∧ γ u ≤ γmax)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (G : (n : ℕ) → Set (Ω n))
    (hGram : ∀ n ω, ω ∈ G n →
      let A : Matrix (D n) R ℝ := fun i r => F n ω i (some r)
      (((Fintype.card (D n) : ℝ)⁻¹ • (A.transpose * A) - a • 1).PosSemidef ∧
       (b • 1 - (Fintype.card (D n) : ℝ)⁻¹ • (A.transpose * A)).PosSemidef))
    (hbad : Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    ProbabilityLimit μ (fun n ω => ∑ li : R × D n,
      (sourceNormalError (σ n) (fun l i => normalizedQueryMatrix (F n ω) i l) γ
        (fun li => normalizedQueryMatrix (W n ω) li.2 li.1)
        (sourcePopulationReaction γ lam Q
          (sourceGaussianDerivative η (sourceMomentKernel γ Q) hK dφ)) li)^2) 0 := by
  exact finiteSource_normal_error_probability_limit hp μ σ F W Q _ hZ
    γ γmin γmax hmin hγ (fun s => (hK s).isUnit) lam _
    (sourceMomentReaction_gaussian_population η γ Q hK lam φ dφ hm hdm hd hb hzero)
    a b ha hab G hGram hbad

end AmpLean
