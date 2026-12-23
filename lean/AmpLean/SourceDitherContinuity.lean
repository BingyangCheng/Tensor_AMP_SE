import AmpLean.SourceDitherQueries
import AmpLean.SourceGaussianMomentContinuity

/-! Joint amplitude and query-dither continuity of source moments. Dither
coordinates are integrated out of history derivatives; the query Gram keeps
its explicit diagonal shift. This remains valid at zero dither and singular
Gaussian factors. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1700000

theorem euclideanGaussianRow_dither_forget {C K R D : Type*}
    [Fintype C] [Fintype K] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ) :
    MeasurePreserving (euclideanDitherBase C K R)
      (euclideanGaussianRowLaw (gaussianDitherCovariateLaw η) L)
      (euclideanGaussianRowLaw η L) := by
  have hfst : MeasurePreserving
      (Prod.fst : EuclideanSpace ℝ (C ⊕ R) × (K → ℝ) → EuclideanSpace ℝ (C ⊕ R))
      ((euclideanGaussianRowLaw η L).prod (standardGaussianVector K))
      (euclideanGaussianRowLaw η L) := ⟨measurable_fst, by simp⟩
  exact hfst.comp (euclideanGaussianRow_dither_split η L)

theorem euclideanGaussianRow_dither_integral {C K R D : Type*}
    [Fintype C] [Fintype K] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η] (L : Matrix R D ℝ)
    (f : EuclideanSpace ℝ (C ⊕ R) → ℝ) (hf : Measurable f) :
    (∫ x, f (euclideanDitherBase C K R x)
      ∂euclideanGaussianRowLaw (gaussianDitherCovariateLaw η) L) =
      ∫ x, f x ∂euclideanGaussianRowLaw η L := by
  have hp := euclideanGaussianRow_dither_forget (K := K) η L
  have hi := integral_map (μ := euclideanGaussianRowLaw (gaussianDitherCovariateLaw η) L)
    hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm

theorem sourceGaussianDitherQueryDerivative_eq {S J K R D : Type*} {C : S → Type*}
    [Fintype K] [Fintype R] [DecidableEq R] [Fintype D] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (L : S → Matrix R D ℝ)
    (dφ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ s l r, Measurable (fun x => dφ s l x (Pi.single r 1))) :
    sourceGaussianQueryDerivative (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L
      (fun s l x => dφ s l (euclideanDitherBase (C s) K R x)) =
      sourceGaussianQueryDerivative η L dφ := by
  funext s l r
  exact euclideanGaussianRow_dither_integral (K := K) (η s) (L s)
    (fun x => dφ s l x (Pi.single r 1)) (hd s l r)

section Moments
variable {S J K R D : Type*} {C : S → Type*}
    [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ a, (e a)^2) (η s))
    (Lseq : ℕ → S → Matrix R D ℝ) (L : S → Matrix R D ℝ)
    (hL : ∀ s, Tendsto (fun n => Lseq n s) atTop (𝓝 (L s)))
    (lam : S → ℝ) (δseq : ℕ → ℝ) (δ : ℝ)
    (hδseq : ∀ n, 0 ≤ δseq n) (hδ : 0 ≤ δ) (hlimδ : Tendsto δseq atTop (𝓝 δ))

include hη hL hδseq hδ hlimδ

omit [DecidableEq R] in
theorem sourceGaussianDitherQueryOverlap_tendsto
    (φ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (A : S → J → ℝ≥0) (hφ : ∀ s j, LipschitzWith (A s j) (φ s j))
    (ι : J → K) (hι : Function.Injective ι) :
    Tendsto (fun n => sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := K) (η s)) (Lseq n) lam
      (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt (δseq n)) (ι j)))
      atTop (𝓝 (sourceGaussianQueryOverlap
        (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L lam
        (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt δ) (ι j)))) := by
  have hQ := sourceGaussianQueryOverlap_tendsto η hη Lseq L hL lam φ A hφ
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro s
  have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ i) j) s
  have hn := (hlimδ.const_mul (lam s)).mul_const (if i=j then (1 : ℝ) else 0)
  convert he.add hn using 1
  · funext n
    rw [sourceGaussianDitherQueryOverlap_eq η hη (Lseq n) lam φ A hφ ι hι,
      Real.sq_sqrt (hδseq n)]
  · rw [sourceGaussianDitherQueryOverlap_eq η hη L lam φ A hφ ι hι, Real.sq_sqrt hδ]

omit [DecidableEq J] in
theorem sourceGaussianDitherPopulationReaction_tendsto [Fintype S] [DecidableEq S] {p : ℕ}
    (γseq : ℕ → (Fin p → S) → ℝ) (γ : (Fin p → S) → ℝ) (hγ : Tendsto γseq atTop (𝓝 γ))
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (A : S → Option R → ℝ≥0) (hφ : ∀ s j, LipschitzWith (A s j) (φ s j))
    (ι : Option R → K) (hι : Function.Injective ι)
    (dφ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (B : S → Option R → R → ℝ≥0)
    (hd : ∀ s l r, LipschitzWith (B s l r) (fun x => dφ s l x (Pi.single r 1))) :
    Tendsto (fun n => sourceGaussianPopulationReaction
      (fun s => gaussianDitherCovariateLaw (J := K) (η s)) (Lseq n) (γseq n) lam
      (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt (δseq n)) (ι j))
      (fun s j x => dφ s j (euclideanDitherBase (C s) K R x)))
      atTop (𝓝 (sourceGaussianPopulationReaction
        (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L γ lam
        (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt δ) (ι j))
        (fun s j x => dφ s j (euclideanDitherBase (C s) K R x)))) := by
  have hQ := sourceGaussianDitherQueryOverlap_tendsto η hη Lseq L hL lam
    δseq δ hδseq hδ hlimδ φ A hφ ι hι
  have hj := sourceGaussianQueryDerivative_tendsto η hη Lseq L hL dφ B hd
  unfold sourceGaussianPopulationReaction
  simp_rw [sourceGaussianDitherQueryDerivative_eq η _ dφ
    (fun s l r => (hd s l r).continuous.measurable)]
  have hZ := hγ.prodMk_nhds (hQ.prodMk_nhds hj)
  have hmap := (continuous_sourcePopulationReaction_joint (R := R) (p := p) lam).tendsto
    (γ, sourceGaussianQueryOverlap (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L lam
      (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt δ) (ι j)),
      sourceGaussianQueryDerivative η L dφ)
  have hout := hmap.comp hZ
  exact hout

end Moments
end AmpLean
