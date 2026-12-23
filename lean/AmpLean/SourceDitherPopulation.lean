import AmpLean.SourceDitherContinuity
import AmpLean.SourceFillContinuity

/-! Actual population recursion with fixed-horizon Gaussian query dither.
The factors are constructed by the source recursion on enlarged static
coordinates. Their joint amplitude/dither limit is proved by induction, and
the zero-dither endpoint is identified with the original population factors. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2400000

section Population
variable {S K : Type} {C : S → Type*}
    [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K] [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ))
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (ι : (t : ℕ) → Option (GaussianStackIndex Unit t) → K)

noncomputable def sourceDitherPopulationFactor (δ : ℝ) (t : ℕ) :=
  sourcePopulationFactor (fun s => gaussianDitherCovariateLaw (J := K) (η s)) γ lam
    (fun u s j => sourceDitherRowMap (φ u s j) (Real.sqrt δ) (ι u j)) t

variable [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ a, (e a)^2) (η s))
    (A : (t : ℕ) → S → Option (GaussianStackIndex Unit t) → ℝ≥0)

include hη

theorem sourceDitherPopulationFactor_zero (T : ℕ)
    (hφ : ∀ t < T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (hι : ∀ t < T, Function.Injective (ι t)) :
    sourceDitherPopulationFactor η γ lam φ ι 0 T = sourcePopulationFactor η γ lam φ T := by
  have hist : ∀ u, u ≤ T → sourceDitherPopulationFactor η γ lam φ ι 0 u =
      sourcePopulationFactor η γ lam φ u := by
    intro u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      have huT : u < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hu
      have hold := ih (Nat.le_of_succ_le hu)
      have hQ : sourceGaussianQueryOverlap
          (fun s => gaussianDitherCovariateLaw (J := K) (η s))
          (sourceDitherPopulationFactor η γ lam φ ι 0 u) lam
          (fun s j => sourceDitherRowMap (φ u s j) (Real.sqrt 0) (ι u j)) =
          sourceGaussianQueryOverlap η (sourcePopulationFactor η γ lam φ u) lam (φ u) := by
        funext i j s
        rw [sourceGaussianDitherQueryOverlap_eq η hη _ lam (φ u) (A u) (hφ u huT)
          (ι u) (hι u huT), Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0),
          mul_zero, zero_mul, add_zero, hold]
      funext s
      change (totalPSDSqrt (sourceFullMomentKernel γ _ s)).submatrix _ _ =
        (totalPSDSqrt (sourceFullMomentKernel γ _ s)).submatrix _ _
      dsimp only [sourceDitherPopulationFactor] at hQ
      rw [hQ]
  exact hist T le_rfl

theorem sourceDitherPopulationQueryGram_posDef (T : ℕ)
    (hφ : ∀ s j, LipschitzWith (A T s j) (φ T s j)) (hι : Function.Injective (ι T))
    (δ : ℝ) (hδ : 0 < δ) (hlam : ∀ s, 0 < lam s) (s : S) :
    (Matrix.of (fun i j => sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := K) (η s))
      (sourceDitherPopulationFactor η γ lam φ ι δ T) lam
      (fun s j => sourceDitherRowMap (φ T s j) (Real.sqrt δ) (ι T j)) i j s)).PosDef :=
  sourceGaussianDitherQueryOverlap_posDef η hη _ lam (φ T) (A T) hφ (ι T) hι δ hδ hlam s

theorem sourceDitherPopulationReaction_zero (T : ℕ)
    (hφ : ∀ t ≤ T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (hι : ∀ t ≤ T, Function.Injective (ι t))
    (dφ : (s : S) → Option (GaussianStackIndex Unit T) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T) →
      (GaussianStackIndex Unit T → ℝ) →L[ℝ] ℝ)
    (hdm : ∀ s l r, Measurable (fun x => dφ s l x (Pi.single r 1))) :
    sourceGaussianPopulationReaction
      (fun s => gaussianDitherCovariateLaw (J := K) (η s))
      (sourceDitherPopulationFactor η γ lam φ ι 0 T) γ lam
      (fun s j => sourceDitherRowMap (φ T s j) (Real.sqrt 0) (ι T j))
      (fun s j x => dφ s j (euclideanDitherBase (C s) K (GaussianStackIndex Unit T) x)) =
      sourceGaussianPopulationReaction η (sourcePopulationFactor η γ lam φ T) γ lam (φ T) dφ := by
  rw [sourceDitherPopulationFactor_zero η γ lam φ ι hη A T
    (fun t ht => hφ t ht.le) (fun t ht => hι t ht.le)]
  unfold sourceGaussianPopulationReaction
  rw [sourceGaussianDitherQueryDerivative_eq η _ dφ hdm]
  have hQ : sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := K) (η s))
      (sourcePopulationFactor η γ lam φ T) lam
      (fun s j => sourceDitherRowMap (φ T s j) (Real.sqrt 0) (ι T j)) =
      sourceGaussianQueryOverlap η (sourcePopulationFactor η γ lam φ T) lam (φ T) := by
    funext i j s
    simpa only [Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] using
      sourceGaussianDitherQueryOverlap_eq η hη _ lam (φ T) (A T) (hφ T le_rfl)
        (ι T) (hι T le_rfl) (Real.sqrt 0) i j s
  rw [hQ]

variable (γseq : ℕ → (Fin p → S) → ℝ) (hγ : Tendsto γseq atTop (𝓝 γ))
    (δseq : ℕ → ℝ) (δ : ℝ) (hδseq : ∀ n, 0 ≤ δseq n) (hδ : 0 ≤ δ)
    (hlimδ : Tendsto δseq atTop (𝓝 δ)) (hlam : ∀ s, 0 ≤ lam s)

include hγ hδseq hδ hlimδ hlam

theorem sourceDitherPopulationFactor_tendsto (T : ℕ)
    (hφ : ∀ t < T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (hι : ∀ t < T, Function.Injective (ι t)) (s : S) :
    Tendsto (fun n => sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) T s)
      atTop (𝓝 (sourceDitherPopulationFactor η γ lam φ ι δ T s)) := by
  have hist : ∀ u, u ≤ T → ∀ s,
      Tendsto (fun n => sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) u s)
        atTop (𝓝 (sourceDitherPopulationFactor η γ lam φ ι δ u s)) := by
    intro u
    induction u with
    | zero => intro _ s; exact tendsto_const_nhds
    | succ u ih =>
      intro hu s
      have huT : u < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hu
      have hold := ih (Nat.le_of_succ_le hu)
      have hQ := sourceGaussianDitherQueryOverlap_tendsto η hη
        (fun n => sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) u)
        (sourceDitherPopulationFactor η γ lam φ ι δ u) hold lam
        δseq δ hδseq hδ hlimδ (φ u) (A u) (hφ u huT) (ι u) (hι u huT)
      have hK := (continuous_sourceFullMomentKernel_joint
        (R := GaussianStackIndex Unit u) (p := p) s).tendsto
          (γ, sourceGaussianQueryOverlap
            (fun s => gaussianDitherCovariateLaw (J := K) (η s))
            (sourceDitherPopulationFactor η γ lam φ ι δ u) lam
            (fun s j => sourceDitherRowMap (φ u s j) (Real.sqrt δ) (ι u j))) |>.comp
              (hγ.prodMk_nhds hQ)
      have hPSD (n : ℕ) := sourceGaussianFullMomentKernel_posSemidef
        (fun s => gaussianDitherCovariateLaw (J := K) (η s))
        (sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) u)
        (fun s => gaussianDitherCovariateLaw_secondMoment (η s) (hη s))
        (γseq n) lam hlam
        (fun s j => sourceDitherRowMap (φ u s j) (Real.sqrt (δseq n)) (ι u j))
        (fun s j => A u s j*‖euclideanDitherBase (C s) K (GaussianStackIndex Unit u)‖₊ +
          ‖Real.sqrt (δseq n)‖₊)
        (fun s j => sourceDitherRowMap_lipschitz (hφ u huT s j) (Real.sqrt (δseq n)) (ι u j)) s
      have hroot := totalPSDSqrt_tendsto _ _ hPSD hK
      let e := sourceNewQueryIndex (GaussianStackIndex Unit u)
      have hc : Continuous (fun M : Matrix (Option (GaussianStackIndex Unit u))
          (Option (GaussianStackIndex Unit u)) ℝ => M.submatrix e.symm e.symm) := by
        change Continuous (fun M : Matrix (Option (GaussianStackIndex Unit u))
          (Option (GaussianStackIndex Unit u)) ℝ => fun i j => M (e.symm i) (e.symm j))
        fun_prop
      have hmap := hc.tendsto (totalPSDSqrt (sourceFullMomentKernel γ
        (sourceGaussianQueryOverlap (fun s => gaussianDitherCovariateLaw (J := K) (η s))
          (sourceDitherPopulationFactor η γ lam φ ι δ u) lam
          (fun s j => sourceDitherRowMap (φ u s j) (Real.sqrt δ) (ι u j))) s))
      have hout := hmap.comp hroot
      exact hout
  exact hist T le_rfl s

omit hδ hlimδ in
theorem sourceDitherPopulationLaw_tendsto_zero (hzero : Tendsto δseq atTop (𝓝 0))
    (T : ℕ) (hφ : ∀ t < T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (hι : ∀ t < T, Function.Injective (ι t)) (s : S) :
    Tendsto (fun n => wassersteinTwo
      (gaussianHistorySecondMomentLaw (η s)
        (sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) T s) (hη s))
      (gaussianHistorySecondMomentLaw (η s) (sourcePopulationFactor η γ lam φ T s) (hη s)))
      atTop (𝓝 0) := by
  have hfactor := sourceDitherPopulationFactor_tendsto η γ lam φ ι hη A γseq hγ
    δseq 0 hδseq le_rfl hzero hlam T hφ hι s
  rw [sourceDitherPopulationFactor_zero η γ lam φ ι hη A T hφ hι] at hfactor
  exact gaussianHistory_wassersteinTwo_tendsto (η s) (hη s) _ _ hfactor

theorem sourceDitherPopulationReaction_tendsto (T : ℕ)
    (hφ : ∀ t ≤ T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (hι : ∀ t ≤ T, Function.Injective (ι t))
    (dφ : (s : S) → Option (GaussianStackIndex Unit T) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T) →
      (GaussianStackIndex Unit T → ℝ) →L[ℝ] ℝ)
    (B : S → Option (GaussianStackIndex Unit T) → GaussianStackIndex Unit T → ℝ≥0)
    (hd : ∀ s l r, LipschitzWith (B s l r) (fun x => dφ s l x (Pi.single r 1))) :
    Tendsto (fun n => sourceGaussianPopulationReaction
      (fun s => gaussianDitherCovariateLaw (J := K) (η s))
      (sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) T) (γseq n) lam
      (fun s j => sourceDitherRowMap (φ T s j) (Real.sqrt (δseq n)) (ι T j))
      (fun s j x => dφ s j (euclideanDitherBase (C s) K (GaussianStackIndex Unit T) x)))
      atTop (𝓝 (sourceGaussianPopulationReaction
        (fun s => gaussianDitherCovariateLaw (J := K) (η s))
        (sourceDitherPopulationFactor η γ lam φ ι δ T) γ lam
        (fun s j => sourceDitherRowMap (φ T s j) (Real.sqrt δ) (ι T j))
        (fun s j x => dφ s j (euclideanDitherBase (C s) K (GaussianStackIndex Unit T) x)))) :=
  sourceGaussianDitherPopulationReaction_tendsto η hη _ _
    (fun s => sourceDitherPopulationFactor_tendsto η γ lam φ ι hη A γseq hγ
      δseq δ hδseq hδ hlimδ hlam T (fun t ht => hφ t ht.le) (fun t ht => hι t ht.le) s)
    lam δseq δ hδseq hδ hlimδ γseq γ hγ (φ T) (A T) (hφ T le_rfl)
    (ι T) (hι T le_rfl) dφ B hd

omit hδ hlimδ in
theorem sourceDitherPopulationReaction_tendsto_zero (hzero : Tendsto δseq atTop (𝓝 0))
    (T : ℕ) (hφ : ∀ t ≤ T, ∀ s j, LipschitzWith (A t s j) (φ t s j))
    (hι : ∀ t ≤ T, Function.Injective (ι t))
    (dφ : (s : S) → Option (GaussianStackIndex Unit T) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit T) →
      (GaussianStackIndex Unit T → ℝ) →L[ℝ] ℝ)
    (B : S → Option (GaussianStackIndex Unit T) → GaussianStackIndex Unit T → ℝ≥0)
    (hd : ∀ s l r, LipschitzWith (B s l r) (fun x => dφ s l x (Pi.single r 1))) :
    Tendsto (fun n => sourceGaussianPopulationReaction
      (fun s => gaussianDitherCovariateLaw (J := K) (η s))
      (sourceDitherPopulationFactor η (γseq n) lam φ ι (δseq n) T) (γseq n) lam
      (fun s j => sourceDitherRowMap (φ T s j) (Real.sqrt (δseq n)) (ι T j))
      (fun s j x => dφ s j (euclideanDitherBase (C s) K (GaussianStackIndex Unit T) x)))
      atTop (𝓝 (sourceGaussianPopulationReaction η (sourcePopulationFactor η γ lam φ T)
        γ lam (φ T) dφ)) := by
  have h := sourceDitherPopulationReaction_tendsto η γ lam φ ι hη A γseq hγ
    δseq 0 hδseq le_rfl hzero hlam T hφ hι dφ B hd
  rw [sourceDitherPopulationReaction_zero η γ lam φ ι hη A T hφ hι dφ
    (fun s l r => (hd s l r).continuous.measurable)] at h
  exact h

end Population
end AmpLean
