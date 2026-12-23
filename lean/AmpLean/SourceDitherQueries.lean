import AmpLean.GaussianDitherRows
import AmpLean.SourcePopulationConstruction

/-! The source query maps with Gaussian dither in their static coordinates.
The history derivative is unchanged, and the actual weighted query overlaps
have an explicit diagonal shift. The field factor may be singular. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1500000

noncomputable def sourceDitherRowMap {C K R : Type*}
    [Fintype C] [Fintype K] [Fintype R]
    (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ) (c : ℝ) (k : K)
    (x : EuclideanSpace ℝ ((C ⊕ K) ⊕ R)) : ℝ :=
  φ (euclideanDitherBase C K R x) + c*x (Sum.inl (Sum.inr k))

theorem sourceDitherRowMap_lipschitz {C K R : Type*}
    [Fintype C] [Fintype K] [Fintype R]
    {φ : EuclideanSpace ℝ (C ⊕ R) → ℝ} {A : ℝ≥0} (hφ : LipschitzWith A φ)
    (c : ℝ) (k : K) :
    LipschitzWith (A*‖euclideanDitherBase C K R‖₊ + ‖c‖₊) (sourceDitherRowMap φ c k) := by
  have hbase := hφ.comp (euclideanDitherBase C K R).lipschitz
  have hnoise : LipschitzWith ‖c‖₊
      (fun x : EuclideanSpace ℝ ((C ⊕ K) ⊕ R) => c*x (Sum.inl (Sum.inr k))) := by
    simpa only [mul_one, smul_eq_mul, Function.comp_def] using
      (lipschitzWith_smul (β := ℝ) c).comp (euclidean_coordinate_lipschitz (Sum.inl (Sum.inr k)))
  exact hbase.add hnoise

theorem sourceDitherRowMap_history_derivative {C K R : Type*}
    [Fintype C] [Fintype K] [Fintype R]
    (φ : EuclideanSpace ℝ (C ⊕ R) → ℝ)
    (dφ : EuclideanSpace ℝ (C ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (hd : ∀ e w, HasFDerivAt (fun v => φ (euclideanHistoryEquiv C R (e,v)))
      (dφ (euclideanHistoryEquiv C R (e,w))) w)
    (c : ℝ) (k : K) (e : C ⊕ K → ℝ) (w : R → ℝ) :
    HasFDerivAt (fun v => sourceDitherRowMap φ c k (euclideanHistoryEquiv (C ⊕ K) R (e,v)))
      (dφ (euclideanHistoryEquiv C R ((fun a => e (Sum.inl a)),w))) w := by
  exact (hd (fun a => e (Sum.inl a)) w).add_const (c*e (Sum.inr k))

theorem sourceDitherRowMap_product {C K R D : Type*}
    [Fintype C] [Fintype K] [DecidableEq K] [Fintype R] [Fintype D]
    (η : Measure (C → ℝ)) [IsProbabilityMeasure η]
    (hη : Integrable (fun e : C → ℝ => ∑ a, (e a)^2) η) (L : Matrix R D ℝ)
    {φ ψ : EuclideanSpace ℝ (C ⊕ R) → ℝ} {A B : ℝ≥0}
    (hφ : LipschitzWith A φ) (hψ : LipschitzWith B ψ) (c : ℝ) (i j : K) :
    (∫ x, sourceDitherRowMap φ c i x * sourceDitherRowMap ψ c j x
      ∂euclideanGaussianRowLaw (gaussianDitherCovariateLaw η) L) =
      (∫ x, φ x*ψ x ∂euclideanGaussianRowLaw η L) + c^2*(if i=j then 1 else 0) := by
  letI : IsProbabilityMeasure (euclideanGaussianRowLaw η L) :=
    isProbabilityMeasure_map (measurable_euclideanGaussianRow L).aemeasurable
  have hp := euclideanGaussianRow_dither_split (J := K) η L
  have hm : Measurable (fun z : EuclideanSpace ℝ (C ⊕ R) × (K → ℝ) =>
      (φ z.1+c*z.2 i)*(ψ z.1+c*z.2 j)) := by
    exact ((hφ.continuous.measurable.comp measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))).mul
      ((hψ.continuous.measurable.comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))
  have hi := integral_map (μ := euclideanGaussianRowLaw (gaussianDitherCovariateLaw η) L)
    hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm.trans (gaussianDither_query_product (euclideanGaussianRowLaw η L)
    (euclideanGaussianRow_query_memLp η L hη hφ)
    (euclideanGaussianRow_query_memLp η L hη hψ) c i j)

section Species
variable {S J K R D : Type*} {C : S → Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype R] [Fintype D] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, IsProbabilityMeasure (η s)]
    (hη : ∀ s, Integrable (fun e : C s → ℝ => ∑ a, (e a)^2) (η s))
    (L : S → Matrix R D ℝ) (lam : S → ℝ)
    (φ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (A : S → J → ℝ≥0) (hφ : ∀ s j, LipschitzWith (A s j) (φ s j))
    (ι : J → K) (hι : Function.Injective ι)

include hη hφ hι

omit [Fintype J] in
theorem sourceGaussianDitherQueryOverlap_eq (c : ℝ) (i j : J) (s : S) :
    sourceGaussianQueryOverlap (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L lam
      (fun s j => sourceDitherRowMap (φ s j) c (ι j)) i j s =
      sourceGaussianQueryOverlap η L lam φ i j s + lam s*c^2*(if i=j then 1 else 0) := by
  unfold sourceGaussianQueryOverlap
  rw [sourceDitherRowMap_product (η s) (hη s) (L s) (hφ s i) (hφ s j)]
  simp only [hι.eq_iff]
  ring

theorem sourceGaussianDitherQueryOverlap_lower (δ : ℝ) (hδ : 0 ≤ δ)
    (hlam : ∀ s, 0 ≤ lam s) (s : S) :
    (Matrix.of (fun i j => sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L lam
      (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt δ) (ι j)) i j s) -
        (lam s*δ) • (1 : Matrix J J ℝ)).PosSemidef := by
  have he : Matrix.of (fun i j => sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L lam
      (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt δ) (ι j)) i j s) -
        (lam s*δ) • (1 : Matrix J J ℝ) =
      Matrix.of (fun i j => sourceGaussianQueryOverlap η L lam φ i j s) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      sourceGaussianDitherQueryOverlap_eq η hη L lam φ A hφ ι hι, Real.sq_sqrt hδ]
    ring
  rw [he]
  exact sourceGaussianQueryOverlap_posSemidef η L hη lam hlam φ A hφ s

theorem sourceGaussianDitherQueryOverlap_posDef (δ : ℝ) (hδ : 0 < δ)
    (hlam : ∀ s, 0 < lam s) (s : S) :
    (Matrix.of (fun i j => sourceGaussianQueryOverlap
      (fun s => gaussianDitherCovariateLaw (J := K) (η s)) L lam
      (fun s j => sourceDitherRowMap (φ s j) (Real.sqrt δ) (ι j)) i j s)).PosDef := by
  have hbase := sourceGaussianDitherQueryOverlap_lower η hη L lam φ A hφ ι hι δ hδ.le
    (fun v => (hlam v).le) s
  have hnoise : ((lam s*δ) • (1 : Matrix J J ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.posDef_diagonal_iff.mpr (fun _ => mul_pos (hlam s) hδ)
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hbase hnoise

end Species
end AmpLean
