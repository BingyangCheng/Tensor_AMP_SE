import AmpLean.GaussianStack
import AmpLean.GaussianStoppedHistory

/-! Identification of the recursively constructed finite-history posterior
with regression on the actual stack of past linear queries. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

def GaussianStackIndex (R : Type) : ℕ → Type
  | 0 => Empty
  | t + 1 => GaussianStackIndex R t ⊕ R

instance gaussianStackIndexFintype {R : Type} [Fintype R] :
    (t : ℕ) → Fintype (GaussianStackIndex R t)
  | 0 => inferInstanceAs (Fintype Empty)
  | t + 1 => by
      letI := gaussianStackIndexFintype (R := R) t
      exact inferInstanceAs (Fintype (GaussianStackIndex R t ⊕ R))

instance gaussianStackIndexDecidableEq {R : Type} [DecidableEq R] :
    (t : ℕ) → DecidableEq (GaussianStackIndex R t)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | t + 1 => by
      letI := gaussianStackIndexDecidableEq (R := R) t
      exact inferInstanceAs (DecidableEq (GaussianStackIndex R t ⊕ R))

section HistoryStack
variable {Θ D R : Type} [MeasurableSpace Θ] [Fintype D] [Fintype R]
    [DecidableEq D] [DecidableEq R]
variable (A : (t : ℕ) → GaussianHistory Θ R t → Matrix R D ℝ)
    (hA : ∀ t, Measurable (A t))

/-- All query matrices selected along the supplied finite history. -/
noncomputable def gaussianHistoryStack :
    (t : ℕ) → GaussianHistory Θ R t → Matrix (GaussianStackIndex R t) D ℝ
  | 0 => fun _ => 0
  | t + 1 => fun θz => Matrix.fromRows (gaussianHistoryStack t θz.1) (A t θz.1)

/-- The same history's observed raw responses, in the matching row order. -/
def gaussianHistoryResponses :
    (t : ℕ) → GaussianHistory Θ R t → GaussianStackIndex R t → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun θz => Sum.elim (gaussianHistoryResponses t θz.1) θz.2

omit [MeasurableSpace Θ] [Fintype R] [DecidableEq D] [DecidableEq R] in
/-- The stacked constraints really are the responses of the same underlying
vector, not a separately constructed query list. -/
theorem gaussian_history_stack_response {Ω : Type*}
    (e : Ω → Θ) (G : Ω → D → ℝ) (t : ℕ) (ω : Ω) :
    (gaussianHistoryStack A t (gaussianObservedHistory A e G t ω)).mulVec (G ω) =
      gaussianHistoryResponses t (gaussianObservedHistory A e G t ω) := by
  induction t with
  | zero => exact Matrix.zero_mulVec _
  | succ t ih =>
      change (Matrix.fromRows (gaussianHistoryStack A t (gaussianObservedHistory A e G t ω))
        (A t (gaussianObservedHistory A e G t ω))).mulVec (G ω) = _
      rw [Matrix.fromRows_mulVec, ih]
      rfl

/-- For every finite history with positive definite stacked response Gram,
both recursively computed posterior parameters equal the stacked formulas. -/
theorem gaussian_history_parameters_stacked (t : ℕ) (θ : GaussianHistory Θ R t)
    (h : (gaussianHistoryStack A t θ * (gaussianHistoryStack A t θ).transpose).PosDef) :
    (gaussianHistoryBelief A hA t).mean θ =
        (gaussianRegression (gaussianHistoryStack A t θ)).mulVec (gaussianHistoryResponses t θ) ∧
      (gaussianHistoryBelief A hA t).factor θ = gaussianResidual (gaussianHistoryStack A t θ) := by
  induction t with
  | zero =>
      constructor
      · change (0 : D → ℝ) = (gaussianRegression (0 : Matrix Empty D ℝ)).mulVec 0
        rw [Matrix.mulVec_zero]
      · change (1 : Matrix D D ℝ) = gaussianResidual (0 : Matrix Empty D ℝ)
        simp only [gaussianResidual, Matrix.mul_zero, sub_zero]
  | succ t ih =>
      change (Matrix.fromRows (gaussianHistoryStack A t θ.1) (A t θ.1) *
        (Matrix.fromRows (gaussianHistoryStack A t θ.1) (A t θ.1)).transpose).PosDef at h
      have hb : (Matrix.fromBlocks
          (gaussianHistoryStack A t θ.1 * (gaussianHistoryStack A t θ.1).transpose)
          (gaussianHistoryStack A t θ.1 * (A t θ.1).transpose)
          (gaussianHistoryStack A t θ.1 * (A t θ.1).transpose).transpose
          (A t θ.1 * (A t θ.1).transpose)).PosDef := by
        simpa only [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
          Matrix.transpose_mul, Matrix.transpose_transpose] using h
      obtain ⟨hm, hB⟩ := ih θ.1 (block_posDef_left _ _ _ hb)
      constructor
      · change gaussianUpdateMean ((gaussianHistoryBelief A hA t).mean θ.1)
          ((gaussianHistoryBelief A hA t).factor θ.1) (A t θ.1) θ.2 = _
        rw [hm, hB]
        exact gaussian_stacked_mean _ _ h _ _
      · change gaussianUpdateFactor ((gaussianHistoryBelief A hA t).factor θ.1) (A t θ.1) = _
        rw [hB]
        exact gaussian_stacked_residual _ _ h

/-- The finite-history posterior kernel has exactly the manuscript's stacked
regression mean plus orthogonal Gaussian residual representation. -/
theorem gaussian_history_kernel_stacked (t : ℕ) (θ : GaussianHistory Θ R t)
    (h : (gaussianHistoryStack A t θ * (gaussianHistoryStack A t θ).transpose).PosDef) :
    (gaussianHistoryBelief A hA t).kernel θ =
      (standardGaussianVector D).map (fun g =>
        (gaussianRegression (gaussianHistoryStack A t θ)).mulVec (gaussianHistoryResponses t θ) +
          (gaussianResidual (gaussianHistoryStack A t θ)).mulVec g) := by
  obtain ⟨hm, hB⟩ := gaussian_history_parameters_stacked A hA t θ h
  rw [GaussianBelief.kernel, affineGaussianKernel_apply, hm, hB]

/-- Positivity of the enlarged stacked Gram implies the exact innovation
condition used by the adaptive-conditioning interface. -/
theorem gaussian_history_innovation_posDef (t : ℕ) (θ : GaussianHistory Θ R t)
    (h : (Matrix.fromRows (gaussianHistoryStack A t θ) (A t θ) *
      (Matrix.fromRows (gaussianHistoryStack A t θ) (A t θ)).transpose).PosDef) :
    ((A t θ * (gaussianHistoryBelief A hA t).factor θ) *
      (A t θ * (gaussianHistoryBelief A hA t).factor θ).transpose).PosDef := by
  have hb : (Matrix.fromBlocks
      (gaussianHistoryStack A t θ * (gaussianHistoryStack A t θ).transpose)
      (gaussianHistoryStack A t θ * (A t θ).transpose)
      (gaussianHistoryStack A t θ * (A t θ).transpose).transpose
      (A t θ * (A t θ).transpose)).PosDef := by
    simpa only [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      Matrix.transpose_mul, Matrix.transpose_transpose] using h
  rw [(gaussian_history_parameters_stacked A hA t θ (block_posDef_left _ _ _ hb)).2]
  exact gaussian_innovation_posDef _ _ h

/-- The finite-history conditioning theorem can use enlarged response-Gram
positivity on each history event instead of postulating innovation inverses. -/
theorem gaussian_stopped_conditioning_of_stack_grams {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → Θ) (G : Ω → D → ℝ) (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector D) (hind : IndepFun e G μ)
    (E : (t : ℕ) → Set (GaussianHistory Θ R t)) (hE : ∀ t, MeasurableSet (E t))
    (T : ℕ) (hgood : ∀ t < T, ∀ θ ∈ E t,
      (Matrix.fromRows (gaussianHistoryStack A t θ) (A t θ) *
        (Matrix.fromRows (gaussianHistoryStack A t θ) (A t θ)).transpose).PosDef) :
    ∀ᵐ θ ∂(gaussianSurvivingMeasure A E μ e G T).map (gaussianObservedHistory A e G T),
      condDistrib G (gaussianObservedHistory A e G T) (gaussianSurvivingMeasure A E μ e G T) θ =
        (gaussianHistoryBelief A hA T).kernel θ := by
  apply gaussian_stopped_history_conditioning A hA E μ e G he hG hnoise hind T hE
  intro t ht θ hθ
  exact (gaussian_history_innovation_posDef A hA t θ (hgood t ht θ hθ)).isUnit

end HistoryStack

end AmpLean
