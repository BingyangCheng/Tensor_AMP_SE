import AmpLean.SourceGaussianHistory
import AmpLean.SourceSpeciesMoments

/-! The species row and moment updates with their targets identified as the
prescribed source SE law. Old row laws, old moments and the L2 comparison
remain explicit induction inputs. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace AmpLean

def appendHistoryRow {E R : Type*} (z : (E × (R → ℝ)) × ℝ) : E × (Option R → ℝ) :=
  (z.1.1, fun r => r.elim z.2 z.1.2)

theorem appendHistoryRow_lipschitz {E R : Type*} [PseudoMetricSpace E] [Fintype R] :
    LipschitzWith 1 (appendHistoryRow (E := E) (R := R)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  change max (dist x.1.1 y.1.1)
    (dist (fun r : Option R => r.elim x.2 x.1.2) (fun r : Option R => r.elim y.2 y.1.2))
      ≤ dist x y
  apply max_le
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro r
    cases r with
    | none => exact le_max_right _ _
    | some r =>
      exact (dist_le_pi_dist x.1.2 y.1.2 r).trans
        ((le_max_right _ _).trans (le_max_left _ _))

theorem source_species_identified_row_limit {Θ D : ℕ → Type*} {E R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (η : Measure E) [IsProbabilityMeasure η]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s))
    (H : (n : ℕ) → Θ n → {i : D n // σ n i = s} → E × (R → ℝ))
    (hH : ∀ n i, Measurable (fun θ => H n θ i))
    (hrow : BoundedLipschitzRowLimit ν H
      (η.prod ((standardGaussianVector R).map
        (sourceMomentKernel_posSemidef γ Q s hG).sqrt.mulVec)))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hW : ∀ n θ (i : {i : D n // σ n i = s}) r, W n θ i r = (H n θ i).2 r)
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
        appendHistoryRow (H n z.1 i, Real.sqrt (Fintype.card (D n)) * X n z i))
      (η.prod ((standardGaussianVector (Option R)).map hG.sqrt.mulVec)) := by
  let ρ := η.prod ((standardGaussianVector R).map
    (sourceMomentKernel_posSemidef γ Q s hG).sqrt.mulVec)
  letI : IsProbabilityMeasure ((standardGaussianVector R).map
      (sourceMomentKernel_posSemidef γ Q s hG).sqrt.mulVec) :=
    isProbabilityMeasure_map (measurable_matrix_mulVec _).aemeasurable
  have hstep := source_species_coupled_row_limit ν σ s H hH ρ hrow
    Prod.snd 1 LipschitzWith.prod_snd W hW γ Q lam hlam hprop hdim X herr
  have hmap := boundedLipschitzRowLimit_map _ _ _ hstep
    appendHistoryRow 1 appendHistoryRow_lipschitz
  have hf : Measurable (fun z : (E × (R → ℝ)) × ℝ =>
      (z.1, gaussianRegressionRow (sourceMomentRegression γ Q s)
        (Real.sqrt (sourceMomentVariance γ Q s)) (z.1.2, z.2))) :=
    measurable_fst.prodMk ((gaussianRegressionRow_lipschitz _ _).continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have he : (((ρ.prod (gaussianReal 0 1)).map
      (fun z : (E × (R → ℝ)) × ℝ =>
        (z.1, gaussianRegressionRow (sourceMomentRegression γ Q s)
          (Real.sqrt (sourceMomentVariance γ Q s)) (z.1.2, z.2)))).map
        appendHistoryRow) =
      η.prod ((standardGaussianVector (Option R)).map hG.sqrt.mulVec) := by
    rw [Measure.map_map appendHistoryRow_lipschitz.continuous.measurable hf]
    exact source_gaussian_history_covariate_extension η γ Q s hG hK
  rw [he] at hmap
  exact hmap

theorem source_species_identified_moment_limits {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, DecidableEq (D n)] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ)
    (hG : (sourceFullMomentKernel γ Q s).PosSemidef)
    (hK : IsUnit (sourceMomentKernel γ Q s))
    (W : (n : ℕ) → Θ n → D n → R → ℝ)
    (hW : ∀ n (i : {i : D n // σ n i = s}) r, Measurable (fun θ => W n θ i r))
    (hC : ProbabilityLimit ν (fun n θ r t => finiteRowAverage
      (fun i : {i : D n // σ n i = s} => W n θ i r * W n θ i t))
      (fun r t => sourceMomentKernel γ Q s r t))
    (lam : ℝ) (hlam : 0 < lam)
    (hprop : Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 lam))
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i - normalizedAffineSample
        (sourceHistoryRegression (σ n) (sourceMomentRegression γ Q)
          (fun li => normalizedQueryMatrix (W n z.1) li.2 li.1))
        (sourcePopulationNoise (σ n) γ Q z.2) i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        (Real.sqrt (Fintype.card (D n)) * X n z i)^2))
      (speciesCovarianceGradient γ (Q none none) s) ∧
    ∀ r, ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i : {i : D n // σ n i = s} =>
        W n z.1 i r * (Real.sqrt (Fintype.card (D n)) * X n z i)))
      (speciesCovarianceGradient γ (Q (some r) none) s) := by
  constructor
  · have h := source_species_coupled_second_moment ν σ s W hW
      (fun r t => sourceMomentKernel γ Q s r t) hC γ Q
      (sourceMomentVariance_nonneg_of_full_kernel γ Q s hG hK)
      lam hlam hprop hdim X herr
    simpa only [sourceMomentRegression_second_identity γ Q s hK] using h
  · intro r
    have h := source_species_coupled_cross_moment ν σ s W hW
      (fun r t => sourceMomentKernel γ Q s r t) hC γ Q r lam hlam hprop hdim X herr
    simpa only [sourceMomentRegression_cross_identity γ Q s hK] using h

end AmpLean
