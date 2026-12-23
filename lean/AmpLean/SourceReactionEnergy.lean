import AmpLean.SourceOnsagerResidual
import AmpLean.SourceOnsagerContinuity

/-! Dimension-independent control of reaction errors by finite-dimensional
moments. Query energy is the sum of the weighted self-overlaps; no separate
query-energy bound is assumed. -/

namespace AmpLean
set_option maxHeartbeats 800000
section ReactionEnergy
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourcePastEnergy (Q : Option R → Option R → S → ℝ) : ℝ :=
  ∑ r : R, ∑ s : S, Q (some r) (some r) s

noncomputable def sourceReactionCoefficientEnergy
    (b c : Option R → R → S → ℝ) : ℝ :=
  ∑ z : Option R × R × S, (b z.1 z.2.1 z.2.2 - c z.1 z.2.1 z.2.2)^2

noncomputable def sourceReactionErrorControl {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Z : (Option R → Option R → S → ℝ) × (S → Option R → R → ℝ))
    (b : Option R → R → S → ℝ) : ℝ :=
  (Fintype.card R : ℝ) * sourceReactionCoefficientEnergy (sourceMomentReaction γ Z.1 Z.2) b *
    sourcePastEnergy Z.1

theorem sourcePastEnergy_eq_query_energy {D : Type*} [Fintype D] [DecidableEq D]
    (σ : D → S) (q : Option R → D → ℝ) :
    sourcePastEnergy (speciesQueryOverlap σ q) = ∑ i : D, ∑ r : R, (q (some r) i)^2 := by
  unfold sourcePastEnergy speciesQueryOverlap
  rw [Finset.sum_comm (s := (Finset.univ : Finset D))]
  apply Finset.sum_congr rfl
  intro r hr
  simpa only [one_mul, ← pow_two] using
    (species_weighted_sum σ (fun _ => 1) (q (some r)) (q (some r))).symm

theorem sourceReactionCoefficientEnergy_nonneg (b c : Option R → R → S → ℝ) :
    0 ≤ sourceReactionCoefficientEnergy b c :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sourceReactionCoefficientEnergy_self (b : Option R → R → S → ℝ) :
    sourceReactionCoefficientEnergy b b = 0 := by
  simp [sourceReactionCoefficientEnergy]

theorem sourceReactionCoefficient_sq_le (b c : Option R → R → S → ℝ)
    (l : Option R) (r : R) (s : S) :
    (b l r s - c l r s)^2 ≤ sourceReactionCoefficientEnergy b c :=
  Finset.single_le_sum (fun z _ => sq_nonneg
    (b z.1 z.2.1 z.2.2 - c z.1 z.2.1 z.2.2)) (Finset.mem_univ (l,r,s))

theorem sourceReactionVector_moment_bound {D : Type*} [Fintype D] [DecidableEq D]
    (σ : D → S) (q : Option R → D → ℝ) (b c : Option R → R → S → ℝ) (l : Option R) :
    ∑ i : D, (sourceReactionVector σ q b l i - sourceReactionVector σ q c l i)^2 ≤
      (Fintype.card R : ℝ) * sourceReactionCoefficientEnergy b c *
        sourcePastEnergy (speciesQueryOverlap σ q) := by
  have he := Real.sq_sqrt (sourceReactionCoefficientEnergy_nonneg b c)
  have h := sourceReactionVector_sq_error σ q b c l
    (Real.sqrt (sourceReactionCoefficientEnergy b c)) (fun r s => by
      rw [he]
      exact sourceReactionCoefficient_sq_le b c l r s)
  simpa only [he, sourcePastEnergy_eq_query_energy] using h

theorem sourceReactionStack_moment_bound {D : Type*} [Fintype D] [DecidableEq D]
    (σ : D → S) (q : Option R → D → ℝ) (b c : Option R → R → S → ℝ) :
    ∑ li : R × D, (sourceReactionVector σ q b (some li.1) li.2 -
      sourceReactionVector σ q c (some li.1) li.2)^2 ≤
      (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) * sourceReactionCoefficientEnergy b c *
        sourcePastEnergy (speciesQueryOverlap σ q)) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _l : R, (Fintype.card R : ℝ) * sourceReactionCoefficientEnergy b c *
        sourcePastEnergy (speciesQueryOverlap σ q) :=
      Finset.sum_le_sum (fun l _ => sourceReactionVector_moment_bound σ q b c (some l))
    _ = _ := by simp

theorem continuous_sourcePastEnergy :
    Continuous (sourcePastEnergy (R := R) (S := S)) := by
  unfold sourcePastEnergy
  fun_prop

theorem continuous_sourceReactionCoefficientEnergy (b : Option R → R → S → ℝ) :
    Continuous (fun c => sourceReactionCoefficientEnergy c b) := by
  unfold sourceReactionCoefficientEnergy
  fun_prop

theorem continuousAt_sourceReactionErrorControl {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) (b : Option R → R → S → ℝ) :
    ContinuousAt (fun Z => sourceReactionErrorControl γ Z b) (Q,C) := by
  have hb := (continuous_sourceReactionCoefficientEnergy b).continuousAt.comp
    (continuousAt_sourceMomentReaction γ Q C hK)
  have hq := continuous_sourcePastEnergy.continuousAt.comp
    (continuous_fst.continuousAt (x := (Q,C)))
  exact (continuousAt_const.mul hb).mul hq

theorem sourceReactionErrorControl_zero {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (C : S → Option R → R → ℝ) :
    sourceReactionErrorControl γ (Q,C) (sourceMomentReaction γ Q C) = 0 := by
  simp [sourceReactionErrorControl, sourceReactionCoefficientEnergy_self]

end ReactionEnergy
end AmpLean
