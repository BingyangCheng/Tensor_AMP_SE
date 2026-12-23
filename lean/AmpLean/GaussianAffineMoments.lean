import AmpLean.GaussianSquareAverage
import AmpLean.GaussianCrossAverage

/-! Second moments of a history-dependent mean plus independent Gaussian
innovation. The mean rows need not be independent or have fourth moments. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean

theorem gaussian_history_square_average_probability_limit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => (z.2 i)^2)) 1 := by
  intro ε hε
  have he (n : ℕ) : {z : Θ n × (D n → ℝ) |
      ε ≤ dist (finiteRowAverage (fun i => (z.2 i)^2)) 1} =
      Set.univ ×ˢ {g | ε ≤ dist (finiteRowAverage (fun i => (g i)^2)) 1} := by
    ext z
    simp
  simpa only [he, measureReal_prod_prod, measureReal_univ_eq_one, one_mul] using
    gaussian_square_average_probability_limit hdim ε hε

theorem finiteRowAverage_affine_square {D : Type*} [Fintype D]
    (m g : D → ℝ) (σ : ℝ) :
    finiteRowAverage (fun i => (m i + σ*g i)^2) =
      finiteRowAverage (fun i => (m i)^2) +
      2*σ*finiteRowAverage (fun i => m i*g i) +
      σ^2*finiteRowAverage (fun i => (g i)^2) := by
  have he (i : D) : (m i + σ*g i)^2 = (m i)^2 + 2*σ*(m i*g i) + σ^2*(g i)^2 := by ring
  simp only [finiteRowAverage, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem finiteRowAverage_affine_cross {D : Type*} [Fintype D]
    (u m g : D → ℝ) (σ : ℝ) :
    finiteRowAverage (fun i => u i*(m i + σ*g i)) =
      finiteRowAverage (fun i => u i*m i) + σ*finiteRowAverage (fun i => u i*g i) := by
  have he (i : D) : u i*(m i + σ*g i) = u i*m i + σ*(u i*g i) := by ring
  simp only [finiteRowAverage, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem gaussian_affine_second_moment_probability_limit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (m : (n : ℕ) → Θ n → D n → ℝ) (hm : ∀ n i, Measurable (fun θ => m n θ i))
    (σ : (n : ℕ) → Θ n → ℝ) (L s : ℝ)
    (henergy : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (m n θ i)^2)) L)
    (hσ : ProbabilityLimit ν σ s)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => (m n z.1 i + σ n z.1*z.2 i)^2)) (L+s^2) := by
  have he := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) _ L henergy
  have hs := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) σ s hσ
  have hc := gaussian_history_cross_average_probability_limit ν m hm L henergy hdim
  have hg := gaussian_history_square_average_probability_limit ν hdim
  have hj := probabilityLimit_prod _ _ _ (L,s) (0,1)
    (probabilityLimit_prod _ _ _ L s he hs) (probabilityLimit_prod _ _ _ 0 1 hc hg)
  have ht := probabilityLimit_continuousAt _ _ ((L,s),(0,1)) hj
    (fun z : (ℝ×ℝ)×(ℝ×ℝ) => z.1.1 + 2*z.1.2*z.2.1 + z.1.2^2*z.2.2) (by fun_prop)
  simpa only [finiteRowAverage_affine_square, mul_zero, add_zero, mul_one] using ht

theorem gaussian_affine_history_cross_probability_limit {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (u m : (n : ℕ) → Θ n → D n → ℝ) (hu : ∀ n i, Measurable (fun θ => u n θ i))
    (σ : (n : ℕ) → Θ n → ℝ) (U R s : ℝ)
    (henergy : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => (u n θ i)^2)) U)
    (hcross : ProbabilityLimit ν (fun n θ => finiteRowAverage (fun i => u n θ i*m n θ i)) R)
    (hσ : ProbabilityLimit ν σ s)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => finiteRowAverage (fun i => u n z.1 i*(m n z.1 i + σ n z.1*z.2 i))) R := by
  have hr := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) _ R hcross
  have hs := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) σ s hσ
  have hc := gaussian_history_cross_average_probability_limit ν u hu U henergy hdim
  have hj := probabilityLimit_prod _ _ _ R (s,0) hr (probabilityLimit_prod _ _ _ s 0 hs hc)
  have ht := probabilityLimit_continuousAt _ _ (R,(s,0)) hj
    (fun z : ℝ×(ℝ×ℝ) => z.1 + z.2.1*z.2.2) (by fun_prop)
  simpa only [finiteRowAverage_affine_cross, mul_zero, add_zero] using ht

end AmpLean
