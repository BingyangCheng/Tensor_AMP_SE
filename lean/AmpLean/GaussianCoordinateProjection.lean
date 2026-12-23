import AmpLean.GaussianModel

/-! Restriction to any deterministic injective list of Gaussian coordinates.
The history coordinate is retained, so the result applies on history/noise
product spaces without imposing independence among the history rows. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean

theorem standardGaussianVector_projection {D U : Type*} [Fintype D] [Fintype U]
    (e : U → D) (he : Function.Injective e) :
    MeasurePreserving (fun g : D → ℝ => fun i : U => g (e i))
      (standardGaussianVector D) (standardGaussianVector U) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (e i)), ?_⟩
  have hi := standardGaussianVector_independent.precomp he
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : U => (measurable_pi_apply (e i)).aemeasurable)).mp hi
  change (standardGaussianVector D).map (fun g : D → ℝ => fun i : U => g (e i)) =
    Measure.pi (fun i : U => (standardGaussianVector D).map (fun g => g (e i))) at h
  simp_rw [standardGaussianVector_marginal] at h
  exact h

theorem standardGaussianVector_history_projection {Θ D U : Type*}
    [MeasurableSpace Θ] [Fintype D] [Fintype U]
    (ν : Measure Θ) [SFinite ν] (e : U → D) (he : Function.Injective e) :
    MeasurePreserving (fun z : Θ × (D → ℝ) => (z.1, fun i : U => z.2 (e i)))
      (ν.prod (standardGaussianVector D)) (ν.prod (standardGaussianVector U)) := by
  exact (MeasurePreserving.id ν).prod (standardGaussianVector_projection e he)

end AmpLean
