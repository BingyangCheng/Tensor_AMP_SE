import AmpLean.MeasurableSourceInnovation

/-! The actual source regression and Schur variance as functions of the
finite-dimensional weighted overlap history. Inverse continuity is used only
at a nonsingular limiting history kernel. -/

namespace AmpLean
set_option maxHeartbeats 800000
section SourceMomentContinuity
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

noncomputable def sourceMomentKernel {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S) : Matrix R R ℝ :=
  fun r t => speciesCovarianceGradient γ (Q (some r) (some t)) s

noncomputable def sourceMomentCross {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S) : R → ℝ :=
  fun r => speciesCovarianceGradient γ (Q (some r) none) s

noncomputable def sourceMomentRegression {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S) : R → ℝ :=
  (sourceMomentKernel γ Q s)⁻¹.mulVec (sourceMomentCross γ Q s)

noncomputable def sourceMomentVariance {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S) : ℝ :=
  speciesCovarianceGradient γ (Q none none) s -
    dotProduct (sourceMomentCross γ Q s) (sourceMomentRegression γ Q s)

theorem sourceHistoryKernel_eq_moments {D : Type*} [Fintype D] [DecidableEq D]
    {p : ℕ} (σ : D → S) (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    sourceHistoryKernel σ q γ = sourceMomentKernel γ (speciesQueryOverlap σ q) := rfl

theorem sourceNewRegression_eq_moments {D : Type*} [Fintype D] [DecidableEq D]
    {p : ℕ} (σ : D → S) (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    sourceNewRegression σ q γ = sourceMomentRegression γ (speciesQueryOverlap σ q) := rfl

theorem sourceInnovationVariance_eq_moments {D : Type*} [Fintype D] [DecidableEq D]
    {p : ℕ} (σ : D → S) (q : Option R → D → ℝ) (γ : (Fin p → S) → ℝ) :
    sourceInnovationVariance σ q γ = sourceMomentVariance γ (speciesQueryOverlap σ q) := rfl

theorem continuous_sourceMomentKernel {p : ℕ} (γ : (Fin p → S) → ℝ) (s : S) :
    Continuous (fun Q : Option R → Option R → S → ℝ => sourceMomentKernel γ Q s) := by
  unfold sourceMomentKernel speciesCovarianceGradient
  fun_prop

theorem continuous_sourceMomentCross {p : ℕ} (γ : (Fin p → S) → ℝ) (s : S) :
    Continuous (fun Q : Option R → Option R → S → ℝ => sourceMomentCross γ Q s) := by
  unfold sourceMomentCross speciesCovarianceGradient
  fun_prop

theorem continuousAt_real_matrix_inverse (A : Matrix R R ℝ) (hA : IsUnit A) :
    ContinuousAt (fun M : Matrix R R ℝ => M⁻¹) A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd

theorem continuousAt_sourceMomentInverse {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ContinuousAt (fun V => (sourceMomentKernel γ V s)⁻¹) Q := by
  have hi : ContinuousAt (fun V => sourceMomentKernel γ V s) Q :=
    (continuous_sourceMomentKernel γ s).continuousAt
  have ho : ContinuousAt (fun M : Matrix R R ℝ => M⁻¹) (sourceMomentKernel γ Q s) :=
    continuousAt_real_matrix_inverse _ hK
  exact ContinuousAt.comp (f := fun V => sourceMomentKernel γ V s) (x := Q) ho hi

theorem continuousAt_sourceMomentRegression {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ContinuousAt (fun V => sourceMomentRegression γ V s) Q := by
  have hInv := continuousAt_sourceMomentInverse γ Q s hK
  have hg := (continuous_sourceMomentCross γ s).continuousAt (x := Q)
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hInv.prodMk hg)

theorem continuousAt_sourceMomentVariance {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ) (s : S)
    (hK : IsUnit (sourceMomentKernel γ Q s)) :
    ContinuousAt (fun V => sourceMomentVariance γ V s) Q := by
  have hSelf : Continuous (fun V : Option R → Option R → S → ℝ =>
      speciesCovarianceGradient γ (V none none) s) := by
    unfold speciesCovarianceGradient
    fun_prop
  have hg := (continuous_sourceMomentCross γ s).continuousAt (x := Q)
  have hbeta := continuousAt_sourceMomentRegression γ Q s hK
  have hdot : Continuous (fun xy : (R → ℝ) × (R → ℝ) => dotProduct xy.1 xy.2) := by
    unfold dotProduct
    fun_prop
  exact hSelf.continuousAt.sub (hdot.continuousAt.comp (hg.prodMk hbeta))

theorem continuousAt_sourceMomentStdDev {p : ℕ} (γ : (Fin p → S) → ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hK : ∀ s, IsUnit (sourceMomentKernel γ Q s)) :
    ContinuousAt (fun V => fun s => Real.sqrt (sourceMomentVariance γ V s)) Q := by
  apply continuousAt_pi.mpr
  intro s
  exact Real.continuous_sqrt.continuousAt.comp (continuousAt_sourceMomentVariance γ Q s (hK s))

end SourceMomentContinuity
end AmpLean
