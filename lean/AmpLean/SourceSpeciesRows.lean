import AmpLean.SubarrayGaussianRows
import AmpLean.NormalizedGaussianMoments
import AmpLean.SourceNoiseComparison

/-! Identification of the source population comparison on a fixed species.
The row coordinates are the original (unscaled) field history. The BL result
below is conditional on the existing full-field L2 comparison and old row law. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

theorem sourceSpeciesSize_eq_card {D S : Type*} [Fintype D] [DecidableEq S]
    (σ : D → S) (s : S) : sourceSpeciesSize σ s = Fintype.card {i : D // σ i = s} := by
  simpa only [sourceSpeciesSize] using (Fintype.card_subtype (fun i : D => σ i = s)).symm

theorem sourceSpeciesProportion_eq_card {D S : Type*} [Fintype D] [DecidableEq S]
    (σ : D → S) (s : S) : sourceSpeciesProportion σ s =
      (Fintype.card {i : D // σ i = s} : ℝ) / Fintype.card D := by
  rw [sourceSpeciesProportion, sourceSpeciesSize_eq_card]

theorem sourceHistoryRegression_unscale {D R S : Type*} [Fintype D] [Nonempty D]
    [Fintype R] (σ : D → S) (β : S → R → ℝ) (W : Matrix D R ℝ) (i : D) :
    Real.sqrt (Fintype.card D) * sourceHistoryRegression σ β
      (fun li => normalizedQueryMatrix W li.2 li.1) i = ∑ r, β (σ i) r*W i r := by
  have hd : Real.sqrt (Fintype.card D : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)).ne'
  simp only [sourceHistoryRegression, normalizedQueryMatrix, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  field_simp

theorem sourcePopulationSample_species_row {D R S : Type*} [Fintype D] [Nonempty D]
    [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (σ : D → S) (β : S → R → ℝ) (W : Matrix D R ℝ)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (g : D → ℝ) (s : S) (i : {i : D // σ i = s}) :
    Real.sqrt (Fintype.card D) * normalizedAffineSample
      (sourceHistoryRegression σ β (fun li => normalizedQueryMatrix W li.2 li.1))
      (sourcePopulationNoise σ γ Q g) i =
      (∑ r, β s r*W i r) + Real.sqrt (sourceMomentVariance γ Q s)*g i := by
  have h := normalizedAffineSample_unscale
    (sourceHistoryRegression σ β (fun li => normalizedQueryMatrix W li.2 li.1))
    (sourcePopulationNoise σ γ Q g) 1 i.val
  simpa only [one_mul, sourceHistoryRegression_unscale, sourcePopulationNoise, i.property] using h

noncomputable def gaussianRegressionRow {R : Type*} [Fintype R]
    (β : R → ℝ) (c : ℝ) (z : (R → ℝ)×ℝ) : ℝ := (∑ r, β r*z.1 r) + c*z.2

theorem gaussianRegressionRow_lipschitz {R : Type*} [Fintype R]
    (β : R → ℝ) (c : ℝ) :
    LipschitzWith ⟨(∑ r, |β r|)+|c|, by positivity⟩ (gaussianRegressionRow β c) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change |gaussianRegressionRow β c z-gaussianRegressionRow β c w| ≤
    ((∑ r, |β r|)+|c|)*dist z w
  have he : gaussianRegressionRow β c z-gaussianRegressionRow β c w =
      (∑ r, β r*(z.1 r-w.1 r)) + c*(z.2-w.2) := by
    simp only [gaussianRegressionRow, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  have hb (r : R) : |z.1 r-w.1 r| ≤ dist z w := by
    change dist (z.1 r) (w.1 r) ≤ dist z w
    exact (dist_le_pi_dist z.1 w.1 r).trans (le_max_left _ _)
  have hc : |z.2-w.2| ≤ dist z w := by
    change dist z.2 w.2 ≤ dist z w
    exact le_max_right _ _
  calc
    _ ≤ (∑ r, |β r| * |z.1 r-w.1 r|) + |c| * |z.2-w.2| := by
      have hs : |∑ r, β r*(z.1 r-w.1 r)| ≤ ∑ r, |β r| * |z.1 r-w.1 r| := by
        simpa only [abs_mul] using
          (Finset.abs_sum_le_sum_abs (fun r : R => β r*(z.1 r-w.1 r)) Finset.univ)
      exact (abs_add_le _ _).trans (add_le_add hs (le_of_eq (abs_mul _ _)))
    _ ≤ (∑ r, |β r| * dist z w) + |c| * dist z w :=
      add_le_add (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hb r) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    _ = _ := by rw [add_mul, Finset.sum_mul]

theorem source_species_coupled_row_limit {Θ D : ℕ → Type*} {R S E : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (H : (n : ℕ) → Θ n → {i : D n // σ n i = s} → E)
    (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hrow : BoundedLipschitzRowLimit ν H ρ)
    (V : E → R → ℝ) (L : ℝ≥0) (hV : LipschitzWith L V)
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hW : ∀ n θ (i : {i : D n // σ n i = s}) r, W n θ i r = V (H n θ i) r)
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i - normalizedAffineSample
        (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
        (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0) :
    BoundedLipschitzRowLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z (i : {i : D n // σ n i = s}) =>
        (H n z.1 i,Real.sqrt (Fintype.card (D n))*X n z i))
      ((ρ.prod (gaussianReal 0 1)).map (fun z : E×ℝ =>
        (z.1,gaussianRegressionRow (sourceMomentRegression γ Q s)
          (Real.sqrt (sourceMomentVariance γ Q s)) (V z.1,z.2)))) := by
  let f : E×ℝ → ℝ := fun z => gaussianRegressionRow (sourceMomentRegression γ Q s)
    (Real.sqrt (sourceMomentVariance γ Q s)) (V z.1,z.2)
  have hv : LipschitzWith (max L 1) (fun z : E×ℝ => (V z.1,z.2)) := by
    simpa only [mul_one, Function.comp_def] using
      (hV.comp LipschitzWith.prod_fst).prodMk LipschitzWith.prod_snd
  have hf := (gaussianRegressionRow_lipschitz (sourceMomentRegression γ Q s)
    (Real.sqrt (sourceMomentVariance γ Q s))).comp hv
  apply boundedLipschitzRowLimit_coupled_gaussian_subarray ν
    (fun _ i => i.val) (fun _ => Subtype.coe_injective) H hH ρ hrow lam hlam
    (by simpa only [sourceSpeciesProportion_eq_card] using hprop) hdim f _ hf X _ _ herr
  intro n z i
  rw [sourcePopulationSample_species_row]
  simp only [f, gaussianRegressionRow, hW]

end AmpLean
