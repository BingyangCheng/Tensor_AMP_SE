import AmpLean.GaussianAffineMoments
import AmpLean.RowMomentCoupling
import AmpLean.NormalizedRowCoupling

/-! Moment limits in the normalized coordinates used by the source coupling.
The scalar innovation scale is shared within the row group under study.
Species restriction and the chronological source induction are separate steps. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace AmpLean

theorem finiteRowAverage_unscale_square {D : Type*} [Fintype D] [Nonempty D]
    (x : D → ℝ) :
    finiteRowAverage (fun i => (Real.sqrt (Fintype.card D)*x i)^2) = ∑ i, (x i)^2 := by
  simpa only [mul_zero, sub_zero] using finiteRowAverage_unscale_error x (fun _ => 0)

theorem normalizedAffineSample_unscale {D : Type*} [Fintype D] [Nonempty D]
    (m g : D → ℝ) (σ : ℝ) (i : D) :
    Real.sqrt (Fintype.card D)*normalizedAffineSample m (fun j => σ*g j) i =
      Real.sqrt (Fintype.card D)*m i + σ*g i := by
  have hd : Real.sqrt (Fintype.card D : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)).ne'
  simp only [normalizedAffineSample, mul_add, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

theorem finiteRowAverage_unscale_cross {D : Type*} [Fintype D] [Nonempty D]
    (x y : D → ℝ) :
    finiteRowAverage (fun i => (Real.sqrt (Fintype.card D)*x i)*
      (Real.sqrt (Fintype.card D)*y i)) = ∑ i, x i*y i := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (i : D) : (Real.sqrt (Fintype.card D)*x i)*(Real.sqrt (Fintype.card D)*y i) =
      (Fintype.card D : ℝ)*(x i*y i) := by
    calc
      _ = (Real.sqrt (Fintype.card D))^2*(x i*y i) := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg (Fintype.card D))]
  unfold finiteRowAverage
  simp_rw [he]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

theorem normalized_gaussian_coupled_second_moment {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (m : (n : ℕ) → Θ n → D n → ℝ) (hm : ∀ n i, Measurable (fun θ => m n θ i))
    (σ : (n : ℕ) → Θ n → ℝ)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ) (L s : ℝ)
    (hmean : ProbabilityLimit ν (fun n θ => ∑ i, (m n θ i)^2) L)
    (hσ : ProbabilityLimit ν σ s)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i -
        normalizedAffineSample (m n z.1) (fun j => σ n z.1*z.2 j) i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i)^2) (L+s^2) := by
  have hY := gaussian_affine_second_moment_probability_limit ν
    (fun n θ i => Real.sqrt (Fintype.card (D n))*m n θ i)
    (fun n i => (hm n i).const_mul _) σ L s
    (by simpa only [finiteRowAverage_unscale_square] using hmean) hσ hdim
  have hc := row_second_moment_coupling_probability_limit
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n z i => Real.sqrt (Fintype.card (D n))*X n z i)
    (fun n z i => Real.sqrt (Fintype.card (D n))*
      normalizedAffineSample (m n z.1) (fun j => σ n z.1*z.2 j) i) (L+s^2)
    (by simpa only [finiteRowAverage_unscale_error] using herr)
    (by simpa only [normalizedAffineSample_unscale] using hY)
  simpa only [finiteRowAverage_unscale_square] using hc

theorem normalized_gaussian_coupled_history_cross {Θ D : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (u m : (n : ℕ) → Θ n → D n → ℝ) (hu : ∀ n i, Measurable (fun θ => u n θ i))
    (σ : (n : ℕ) → Θ n → ℝ)
    (X : (n : ℕ) → (Θ n × (D n → ℝ)) → D n → ℝ) (U R s : ℝ)
    (henergy : ProbabilityLimit ν (fun n θ => ∑ i, (u n θ i)^2) U)
    (hcross : ProbabilityLimit ν (fun n θ => ∑ i, u n θ i*m n θ i) R)
    (hσ : ProbabilityLimit ν σ s)
    (hdim : Tendsto (fun n => (Fintype.card (D n) : ℝ)) atTop atTop)
    (herr : ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, (X n z i -
        normalizedAffineSample (m n z.1) (fun j => σ n z.1*z.2 j) i)^2) 0) :
    ProbabilityLimit (fun n => (ν n).prod (standardGaussianVector (D n)))
      (fun n z => ∑ i, u n z.1 i*X n z i) R := by
  have hY := gaussian_affine_history_cross_probability_limit ν
    (fun n θ i => Real.sqrt (Fintype.card (D n))*u n θ i)
    (fun n θ i => Real.sqrt (Fintype.card (D n))*m n θ i)
    (fun n i => (hu n i).const_mul _) σ U R s
    (by simpa only [finiteRowAverage_unscale_square] using henergy)
    (by simpa only [finiteRowAverage_unscale_cross] using hcross) hσ hdim
  have hU := probabilityLimit_product_fst ν (fun n => standardGaussianVector (D n)) _ U henergy
  have hc := row_cross_moment_coupling_probability_limit
    (fun n => (ν n).prod (standardGaussianVector (D n)))
    (fun n z i => Real.sqrt (Fintype.card (D n))*u n z.1 i)
    (fun n z i => Real.sqrt (Fintype.card (D n))*X n z i)
    (fun n z i => Real.sqrt (Fintype.card (D n))*
      normalizedAffineSample (m n z.1) (fun j => σ n z.1*z.2 j) i) U R
    (by simpa only [finiteRowAverage_unscale_error] using herr)
    (by simpa only [finiteRowAverage_unscale_square] using hU)
    (by simpa only [normalizedAffineSample_unscale] using hY)
  simpa only [finiteRowAverage_unscale_cross] using hc

end AmpLean
