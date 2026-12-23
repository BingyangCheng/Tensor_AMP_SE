import AmpLean.GaussianAdaptive

/-!
Finite causal histories of linear observations of a single Gaussian vector.
The queries are measurable functions of the preceding history, not independent
random matrices. The posterior parameters and history laws are constructed
recursively. Innovation invertibility remains an explicit hypothesis.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace AmpLean

/-- External covariates followed by a finite list of response vectors. -/
def GaussianHistory (Θ R : Type) : ℕ → Type
  | 0 => Θ
  | t + 1 => GaussianHistory Θ R t × (R → ℝ)

instance gaussianHistoryMeasurableSpace {Θ R : Type} [MeasurableSpace Θ] :
    (t : ℕ) → MeasurableSpace (GaussianHistory Θ R t)
  | 0 => inferInstanceAs (MeasurableSpace Θ)
  | t + 1 => @Prod.instMeasurableSpace _ _ (gaussianHistoryMeasurableSpace t) inferInstance

/-- Measurable posterior parameters, including possibly singular residual factors. -/
structure GaussianBelief (Θ D : Type*) [MeasurableSpace Θ] [Fintype D] where
  mean : Θ → D → ℝ
  factor : Θ → Matrix D D ℝ
  measurable_mean : Measurable mean
  measurable_factor : Measurable factor

noncomputable def GaussianBelief.kernel {Θ D : Type*} [MeasurableSpace Θ] [Fintype D]
    (b : GaussianBelief Θ D) : Kernel Θ (D → ℝ) :=
  affineGaussianKernel b.mean b.factor b.measurable_mean b.measurable_factor

instance {Θ D : Type*} [MeasurableSpace Θ] [Fintype D] (b : GaussianBelief Θ D) :
    IsMarkovKernel b.kernel := by unfold GaussianBelief.kernel; infer_instance

noncomputable def GaussianBelief.initial {Θ D : Type*}
    [MeasurableSpace Θ] [Fintype D] [DecidableEq D] : GaussianBelief Θ D where
  mean := fun _ => 0
  factor := fun _ => 1
  measurable_mean := measurable_const
  measurable_factor := measurable_const

noncomputable def GaussianBelief.update {Θ D R : Type*}
    [MeasurableSpace Θ] [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (b : GaussianBelief Θ D) (A : Θ → Matrix R D ℝ) (hA : Measurable A) :
    GaussianBelief (Θ × (R → ℝ)) D where
  mean := fun θz => gaussianUpdateMean (b.mean θz.1) (b.factor θz.1) (A θz.1) θz.2
  factor := fun θz => gaussianUpdateFactor (b.factor θz.1) (A θz.1)
  measurable_mean := measurable_gaussianUpdateMean _ _ _ b.measurable_mean b.measurable_factor hA
  measurable_factor := (measurable_gaussianUpdateFactor _ _ b.measurable_factor hA).comp measurable_fst

noncomputable def GaussianBelief.response {Θ D R : Type*}
    [MeasurableSpace Θ] [Fintype D] [Fintype R]
    (b : GaussianBelief Θ D) (A : Θ → Matrix R D ℝ) (hA : Measurable A) :
    Kernel Θ (R → ℝ) :=
  gaussianResponseKernel b.mean b.factor A b.measurable_mean b.measurable_factor hA

instance {Θ D R : Type*} [MeasurableSpace Θ] [Fintype D] [Fintype R]
    (b : GaussianBelief Θ D) (A : Θ → Matrix R D ℝ) (hA : Measurable A) :
    IsMarkovKernel (b.response A hA) := by unfold GaussianBelief.response; infer_instance

section Histories
variable {Θ D R : Type} [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
variable (A : (t : ℕ) → GaussianHistory Θ R t → Matrix R D ℝ)
    (hA : ∀ t, Measurable (A t))

/-- The posterior parameters after t observations, computed from the observed history. -/
noncomputable def gaussianHistoryBelief : (t : ℕ) → GaussianBelief (GaussianHistory Θ R t) D
  | 0 => GaussianBelief.initial
  | t + 1 => (gaussianHistoryBelief t).update (A t) (hA t)

/-- The distribution of histories obtained by integrating the successive response kernels. -/
noncomputable def gaussianHistoryLaw (ν : Measure Θ) :
    (t : ℕ) → Measure (GaussianHistory Θ R t)
  | 0 => ν
  | t + 1 => gaussianHistoryLaw ν t ⊗ₘ (gaussianHistoryBelief A hA t).response (A t) (hA t)

instance gaussianHistoryLawFinite (ν : Measure Θ) [IsFiniteMeasure ν] :
    (t : ℕ) → IsFiniteMeasure (gaussianHistoryLaw A hA ν t)
  | 0 => inferInstanceAs (IsFiniteMeasure ν)
  | t + 1 => by
      letI := gaussianHistoryLawFinite ν t
      change IsFiniteMeasure (gaussianHistoryLaw A hA ν t ⊗ₘ _)
      infer_instance

instance gaussianHistoryLawProbability (ν : Measure Θ) [IsProbabilityMeasure ν] :
    (t : ℕ) → IsProbabilityMeasure (gaussianHistoryLaw A hA ν t)
  | 0 => inferInstanceAs (IsProbabilityMeasure ν)
  | t + 1 => by
      letI := gaussianHistoryLawProbability ν t
      change IsProbabilityMeasure (gaussianHistoryLaw A hA ν t ⊗ₘ _)
      infer_instance

/-- Actual causal observations use the same underlying vector G at every time. -/
noncomputable def gaussianObservedHistory {Ω : Type*} (e : Ω → Θ) (G : Ω → D → ℝ) :
    (t : ℕ) → Ω → GaussianHistory Θ R t
  | 0 => e
  | t + 1 => fun ω => (gaussianObservedHistory e G t ω,
      (A t (gaussianObservedHistory e G t ω)).mulVec (G ω))

omit [DecidableEq D] [DecidableEq R] in
include hA in
theorem measurable_gaussianObservedHistory {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G) (t : ℕ) :
    Measurable (gaussianObservedHistory A e G t) := by
  induction t with
  | zero => exact he
  | succ t ih =>
      exact ih.prodMk (measurable_varying_matrix_mulVec _ _ ((hA t).comp ih) hG)

/-- The whole finite-history joint law, with innovation invertibility required only
under each preceding history law. The induction invariant is proved, not assumed
separately at every time. -/
theorem gaussian_finite_history_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ)
    (hgood : ∀ t < T, ∀ᵐ θ ∂gaussianHistoryLaw A hA (μ.map e) t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    μ.map (fun ω => (gaussianObservedHistory A e G T ω, G ω)) =
      gaussianHistoryLaw A hA (μ.map e) T ⊗ₘ (gaussianHistoryBelief A hA T).kernel := by
  induction T with
  | zero => exact gaussian_independent_covariate_start μ e G he hG hnoise hind
  | succ T ih =>
      have hprev := ih (fun t ht => hgood t (Nat.lt_trans ht (Nat.lt_succ_self T)))
      have hh := measurable_gaussianObservedHistory A hA e G he hG T
      have hj := gaussian_adaptive_joint_step (gaussianHistoryLaw A hA (μ.map e) T)
        (gaussianHistoryBelief A hA T).mean (gaussianHistoryBelief A hA T).factor (A T)
        (gaussianHistoryBelief A hA T).measurable_mean
        (gaussianHistoryBelief A hA T).measurable_factor (hA T) (hgood T (Nat.lt_succ_self T))
      change μ.map (fun ω => ((gaussianObservedHistory A e G T ω,
        (A T (gaussianObservedHistory A e G T ω)).mulVec (G ω)), G ω)) = _
      change (gaussianHistoryLaw A hA (μ.map e) T ⊗ₘ
        (gaussianHistoryBelief A hA T).kernel).map _ = _ at hj
      rw [← hprev, Measure.map_map
        ((measurable_fst.prodMk (measurable_historyLinearObservation (A T) (hA T))).prodMk
          measurable_snd) (hh.prodMk hG)] at hj
      exact hj

/-- The marginal of the actual history equals the recursively defined history law. -/
theorem gaussian_finite_history_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ)
    (hgood : ∀ t < T, ∀ᵐ θ ∂gaussianHistoryLaw A hA (μ.map e) t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    μ.map (gaussianObservedHistory A e G T) = gaussianHistoryLaw A hA (μ.map e) T := by
  have hj := gaussian_finite_history_joint_law A hA μ e G he hG hnoise hind T hgood
  have hf := congrArg Measure.fst hj
  rw [Measure.fst_compProd] at hf
  simpa only [Measure.fst, Measure.map_map measurable_fst
    ((measurable_gaussianObservedHistory A hA e G he hG T).prodMk hG), Function.comp_def] using hf

/-- Regular conditional Gaussian law given an arbitrary finite causal history. -/
theorem gaussian_finite_history_conditioning {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (T : ℕ)
    (hgood : ∀ t < T, ∀ᵐ θ ∂gaussianHistoryLaw A hA (μ.map e) t,
      IsUnit ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
        (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose)) :
    ∀ᵐ θ ∂μ.map (gaussianObservedHistory A e G T),
      condDistrib G (gaussianObservedHistory A e G T) μ θ =
        (gaussianHistoryBelief A hA T).kernel θ := by
  have hj := gaussian_finite_history_joint_law A hA μ e G he hG hnoise hind T hgood
  have hh := gaussian_finite_history_law A hA μ e G he hG hnoise hind T hgood
  have hc := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_gaussianObservedHistory A hA e G he hG T) hG
    (gaussianHistoryBelief A hA T).kernel (by rw [hh]; exact hj)
  filter_upwards [hc] with θ hθ
  exact hθ.symm

end Histories

end AmpLean
