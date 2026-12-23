import AmpLean.RowLawTransport
import AmpLean.MappedLawCoupling
import AmpLean.PseudoLipschitzMoments

/-! Joint row statistics under general Lipschitz readouts, which need not be
linear or vanish at the origin. The pushforward is an actual second-moment
law, and all complete empirical PL(2) statistics are transported. -/

open MeasureTheory
open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1600000

theorem PseudoLipschitzTwoWith.comp_lipschitz
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : F → ℝ} {L K : ℝ≥0} (hf : PseudoLipschitzTwoWith L f)
    (g : E → F) (hg : LipschitzWith K g) :
    PseudoLipschitzTwoWith (L*(1+2*‖g 0‖₊+K)*K) (fun x => f (g x)) := by
  intro x y
  have hx : ‖g x‖ ≤ ‖g 0‖+(K : ℝ)*‖x‖ := by
    have h := hg.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    linarith [norm_le_norm_add_norm_sub' (g x) (g 0)]
  have hy : ‖g y‖ ≤ ‖g 0‖+(K : ℝ)*‖y‖ := by
    have h := hg.dist_le_mul y 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    linarith [norm_le_norm_add_norm_sub' (g y) (g 0)]
  have hbase : 1+‖g x‖+‖g y‖ ≤ (1+2*‖g 0‖+(K : ℝ))*(1+‖x‖+‖y‖) := by
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (g 0), K.coe_nonneg,
      mul_nonneg (norm_nonneg (g 0)) (norm_nonneg x),
      mul_nonneg (norm_nonneg (g 0)) (norm_nonneg y)]
  have hdiff : ‖g x-g y‖ ≤ (K : ℝ)*‖x-y‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul x y
  calc
    _ ≤ (L : ℝ)*(1+‖g x‖+‖g y‖)*‖g x-g y‖ := hf (g x) (g y)
    _ ≤ (L : ℝ)*((1+2*‖g 0‖+(K : ℝ))*(1+‖x‖+‖y‖))*((K : ℝ)*‖x-y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbase L.coe_nonneg) hdiff
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
        NNReal.coe_ofNat, coe_nnnorm]; ring

theorem pseudoLipschitzTwoRowLimit_lipschitz
    {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (μ : (n : ℕ) → Measure (Ω n)) (H : (n : ℕ) → Ω n → D n → E)
    (ρ : Measure E) (hrow : PseudoLipschitzTwoRowLimit μ H ρ)
    (g : E → F) (K : ℝ≥0) (hg : LipschitzWith K g) :
    PseudoLipschitzTwoRowLimit μ (fun n ω i => g (H n ω i)) (ρ.map g) := by
  intro f L hf
  have hi : (∫ x, f x ∂ρ.map g) = ∫ x, f (g x) ∂ρ :=
    integral_map hg.continuous.measurable.aemeasurable hf.continuous.measurable.aestronglyMeasurable
  exact (congrArg (fun z : ℝ => ProbabilityLimit μ
    (fun n ω => finiteRowAverage (fun i => f (g (H n ω i)))) z) hi).mpr
      (hrow (fun x => f (g x)) (L*(1+2*‖g 0‖₊+K)*K) (hf.comp_lipschitz g hg))

noncomputable def SecondMomentLaw.mapLipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (μ : SecondMomentLaw E) (g : E → F) (K : ℝ≥0) (hg : LipschitzWith K g) : SecondMomentLaw F where
  measure := μ.measure.map g
  probability := isProbabilityMeasure_map hg.continuous.measurable.aemeasurable
  secondMoment := (integrable_map_measure
    (pseudoLipschitzTwo_norm_sq.continuous.measurable.aestronglyMeasurable)
    hg.continuous.measurable.aemeasurable).mpr
      ((pseudoLipschitzTwo_norm_sq.comp_lipschitz g hg).integrable μ.measure μ.secondMoment)

end AmpLean
