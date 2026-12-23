import AmpLean.ProbabilityProducts

/-! Lifting a history-space probability limit to a product with fresh noise.
The equality uses the full noise mass, not independence of the error terms. -/

open MeasureTheory

namespace AmpLean

theorem probabilityLimit_product_fst {Θ G : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (G n)]
    {E : Type*} [PseudoMetricSpace E]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (μ : (n : ℕ) → Measure (G n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Θ n → E) (x : E) (hX : ProbabilityLimit ν X x) :
    ProbabilityLimit (fun n => (ν n).prod (μ n)) (fun n z => X n z.1) x := by
  intro ε hε
  have he (n : ℕ) : {z : Θ n × G n | ε ≤ dist (X n z.1) x} =
      {θ | ε ≤ dist (X n θ) x} ×ˢ Set.univ := by ext z; simp
  simpa only [he, measureReal_prod_prod, measureReal_univ_eq_one, mul_one] using hX ε hε

end AmpLean
