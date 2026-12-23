import AmpLean.PseudoLipschitzRowLimit
import AmpLean.ProbabilityPullback

/-! PL(2) row laws under actual history pushforwards and linear isometric
coordinate changes. These preserve the whole empirical statistic, not
merely the marginal distribution of an individual row. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem probabilityLimit_map_iff {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (p : (n : ℕ) → Ω n → Θ n)
    (hp : ∀ n, Measurable (p n)) (X : (n : ℕ) → Θ n → E)
    (hX : ∀ n, Measurable (X n)) (x : E) :
    ProbabilityLimit (fun n => (μ n).map (p n)) X x ↔
      ProbabilityLimit μ (fun n ω => X n (p n ω)) x := by
  have he (ε : ℝ) (n : ℕ) : ((μ n).map (p n)).real {θ | ε ≤ dist (X n θ) x} =
      (μ n).real {ω | ε ≤ dist (X n (p n ω)) x} := by
    apply congrArg ENNReal.toReal
    exact Measure.map_apply (hp n) (measurableSet_le measurable_const
      ((continuous_id.dist continuous_const).measurable.comp (hX n)))
  unfold ProbabilityLimit
  simp only [he]

theorem pseudoLipschitzTwoRowLimit_map_iff {Ω Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → Measure (Ω n)) (p : (n : ℕ) → Ω n → Θ n)
    (hp : ∀ n, Measurable (p n)) (H : (n : ℕ) → Θ n → D n → E)
    (hH : ∀ n i, Measurable (fun θ => H n θ i)) (ρ : Measure E) :
    PseudoLipschitzTwoRowLimit (fun n => (μ n).map (p n)) H ρ ↔
      PseudoLipschitzTwoRowLimit μ (fun n ω i => H n (p n ω) i) ρ := by
  have hm (f : E → ℝ) (L : ℝ≥0) (hf : PseudoLipschitzTwoWith L f) (n : ℕ) :
      Measurable (fun θ => finiteRowAverage (fun i => f (H n θ i))) := by
    exact (Finset.measurable_sum _ (fun i _ => hf.continuous.measurable.comp (hH n i))).const_mul _
  constructor
  · intro h f L hf
    exact (probabilityLimit_map_iff μ p hp _ (hm f L hf) _).mp (h f L hf)
  · intro h f L hf
    exact (probabilityLimit_map_iff μ p hp _ (hm f L hf) _).mpr (h f L hf)

theorem pseudoLipschitzTwoRowLimit_linearIsometry {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (D n)]
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (μ : (n : ℕ) → Measure (Ω n)) (H : (n : ℕ) → Ω n → D n → E)
    (ρ : Measure E) (hrow : PseudoLipschitzTwoRowLimit μ H ρ) (e : E →ₗᵢ[ℝ] F) :
    PseudoLipschitzTwoRowLimit μ (fun n ω i => e (H n ω i)) (ρ.map e) := by
  intro f L hf
  have hc : PseudoLipschitzTwoWith L (fun x => f (e x)) := by
    intro x y
    have hn : ‖e x - e y‖ = ‖x - y‖ := by rw [← e.map_sub, e.norm_map]
    simpa only [e.norm_map, hn] using hf (e x) (e y)
  have hi : (∫ x, f x ∂ρ.map e) = ∫ x, f (e x) ∂ρ :=
    integral_map e.continuous.measurable.aemeasurable hf.continuous.measurable.aestronglyMeasurable
  exact (congrArg (fun z : ℝ => ProbabilityLimit μ
    (fun n ω => finiteRowAverage (fun i => f (e (H n ω i)))) z) hi).mpr
      (hrow (fun x => f (e x)) L hc)

end AmpLean
