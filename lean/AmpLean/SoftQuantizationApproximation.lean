import AmpLean.SoftQuantizerConstruction
import AmpLean.SoftQuantizationPL2

/-! Finite soft quantization can approximate any second-moment law on a
proper real inner-product space. Compact ball covers handle the interior;
the existing second-moment deficit controls the exterior. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2400000

section Approximation
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem finiteSoftQuantizer_of_finite_cover (δ : ℝ) (hδ : 0 < δ) (s : Finset E) :
    ∃ (I : Type) (_ : Fintype I) (q : FiniteSoftQuantizer E I) (K : I → ℝ≥0),
      (∀ i, LipschitzWith (K i) (q.weight i)) ∧
      (∀ x, q.cost x ≤ δ^2+‖x‖^2) ∧
      (∀ x, (∃ z ∈ s, ‖x-z‖ ≤ δ/2) → q.cost x ≤ δ^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let q : FiniteSoftQuantizer E Unit :=
      { center := fun _ => 0
        weight := fun _ _ => 1
        measurable_weight := fun _ => measurable_const
        nonneg := fun _ _ => zero_le_one
        sum_one := fun _ => by simp }
    refine ⟨Unit,inferInstance,q,fun _ => 0,fun _ => LipschitzWith.const 1,?_,?_⟩
    · intro x
      simp only [FiniteSoftQuantizer.cost, q, Fintype.sum_unique, one_mul, sub_zero]
      nlinarith [sq_nonneg δ]
    · intro x hx
      simp only [Finset.not_mem_empty, false_and, exists_false] at hx
  | @insert z s hz ih =>
    obtain ⟨I,inst,q,K,hq,hbound,hcover⟩ := ih
    letI := inst
    let h := quantizationBump δ z
    have h0 : ∀ x, 0 ≤ h x := fun x => (quantizationBump_bounds δ z x).1
    have h1 : ∀ x, h x ≤ 1 := fun x => (quantizationBump_bounds δ z x).2
    have hm : Measurable h := (quantizationBump_lipschitz δ z).continuous.measurable
    let q' := q.addCenter z h hm h0 h1
    have hl := q.addCenter_lipschitz z h hm h0 h1 K hq _ (quantizationBump_lipschitz δ z)
    choose K' hK' using hl
    have hnear (x : E) (hx : h x ≠ 0) : ‖x-z‖^2 ≤ δ^2 :=
      (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr (quantizationBump_support δ hδ z x hx).le
    refine ⟨Option I,inferInstance,q',K',hK',?_,?_⟩
    · intro x
      exact q.addCenter_cost_bound z h hm h0 h1 δ x (hnear x)
        (δ^2+‖x‖^2) (by nlinarith [sq_nonneg ‖x‖]) (hbound x)
    · rintro x ⟨y,hy,hxy⟩
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        have he := quantizationBump_eq_one δ hδ z x hxy
        change (q.addCenter z h hm h0 h1).cost x ≤ δ^2
        rw [q.addCenter_cost, show h x=1 from he]
        simp only [one_mul, sub_self, zero_mul, add_zero]
        exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr (by linarith)
      · exact q.addCenter_cost_bound z h hm h0 h1 δ x (hnear x)
          (δ^2) le_rfl (hcover x ⟨y,hy,hxy⟩)

theorem finiteSoftQuantizer_on_ball [ProperSpace E] (δ : ℝ) (hδ : 0 < δ) (R : ℝ) :
    ∃ (I : Type) (_ : Fintype I) (q : FiniteSoftQuantizer E I) (K : I → ℝ≥0),
      (∀ i, LipschitzWith (K i) (q.weight i)) ∧
      (∀ x, q.cost x ≤ δ^2+‖x‖^2) ∧
      (∀ x, ‖x‖ ≤ R → q.cost x ≤ δ^2) := by
  classical
  obtain ⟨s,hs,hfin,hcover⟩ := (isCompact_closedBall (0 : E) R).finite_cover_balls
    (show 0 < δ/2 by positivity)
  obtain ⟨I,inst,q,K,hK,hb,hc⟩ := finiteSoftQuantizer_of_finite_cover δ hδ hfin.toFinset
  refine ⟨I,inst,q,K,hK,hb,?_⟩
  intro x hx
  have hx' : x ∈ Metric.closedBall (0 : E) R := by simpa using hx
  obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hcover hx')
  exact hc x ⟨z,hfin.mem_toFinset.mpr hz,by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hxz).le⟩

omit [BorelSpace E] in
theorem FiniteSoftQuantizer.cost_le_deficit {I : Type*} [Fintype I]
    (q : FiniteSoftQuantizer E I) (δ : ℝ) (r : ℝ≥0)
    (hb : ∀ x, q.cost x ≤ δ^2+‖x‖^2)
    (hc : ∀ x, ‖x‖ ≤ 2*(r : ℝ) → q.cost x ≤ δ^2) (x : E) :
    q.cost x ≤ δ^2+2*(‖x‖^2-clippedNormSquare r x) := by
  by_cases hx : ‖x‖ ≤ 2*(r : ℝ)
  · exact (hc x hx).trans (by nlinarith [(clippedNormSquare_bounds r x).2.1])
  · have hr : (r : ℝ) ≤ ‖x‖ := by linarith [r.coe_nonneg]
    simp only [clippedNormSquare, min_eq_right hr]
    have hs : (2*(r : ℝ))^2 ≤ ‖x‖^2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (le_of_not_ge hx)
    nlinarith [hb x]

variable [InnerProductSpace ℝ E] [ProperSpace E]

theorem finiteSoftQuantizer_small_cost (μ : SecondMomentLaw E) (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (q : FiniteSoftQuantizer E I) (K : I → ℝ≥0),
      (∀ i, LipschitzWith (K i) (q.weight i)) ∧ (∫ x, q.cost x ∂μ.measure) < ε := by
  let δ := Real.sqrt ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsquare : δ^2=ε/4 := by
    have h := Real.sq_sqrt hε.le
    dsimp [δ]
    nlinarith
  have hm : Tendsto (fun k : ℕ => ∫ x : E, clippedNormSquare (k : ℝ≥0) x ∂μ.measure)
      atTop (𝓝 (∫ x : E, ‖x‖^2 ∂μ.measure)) := clippedNormSquare_integral_limit μ.measure μ.secondMoment
    (fun k : ℕ => (k : ℝ≥0)) (by simpa using
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop))
  have ht : Tendsto (fun k : ℕ => (∫ x, ‖x‖^2 ∂μ.measure)-
      ∫ x, clippedNormSquare (k : ℝ≥0) x ∂μ.measure) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ x : E, ‖x‖^2 ∂μ.measure)).sub hm
    rw [sub_self] at h
    exact h
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε/4 by positivity))).exists
  obtain ⟨I,inst,q,K,hK,hb,hc⟩ := finiteSoftQuantizer_on_ball (E := E) δ hδ (2*(k : ℝ))
  letI := inst
  obtain ⟨L,hL⟩ := q.cost_pseudoLipschitzTwo K hK
  have hi := hL.integrable μ.measure μ.secondMoment
  have hic := clippedNormSquare_integrable μ.measure (k : ℝ≥0)
  have hid : Integrable (fun x : E => ‖x‖^2-clippedNormSquare (k : ℝ≥0) x) μ.measure :=
    μ.secondMoment.sub hic
  have him : Integrable (fun x : E => 2*(‖x‖^2-clippedNormSquare (k : ℝ≥0) x)) μ.measure :=
    hid.const_mul 2
  have hb' : (∫ x, q.cost x ∂μ.measure) ≤
      δ^2+2*((∫ x, ‖x‖^2 ∂μ.measure)-∫ x, clippedNormSquare (k : ℝ≥0) x ∂μ.measure) := by
    calc
      _ ≤ ∫ x, δ^2+2*(‖x‖^2-clippedNormSquare (k : ℝ≥0) x) ∂μ.measure := integral_mono hi
        ((integrable_const (δ^2)).add him)
        (q.cost_le_deficit δ (k : ℝ≥0) hb hc)
      _ = _ := by
        rw [integral_add (integrable_const (δ^2)) him,
          integral_const_mul, integral_sub μ.secondMoment hic]
        simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]
  refine ⟨I,inst,q,K,hK,?_⟩
  rw [hsquare] at hb'
  linarith

end Approximation
end AmpLean
