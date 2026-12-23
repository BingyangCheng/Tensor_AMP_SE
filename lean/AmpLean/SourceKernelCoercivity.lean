import AmpLean.ProbabilityLocalizedSupport
import AmpLean.SourceQueryGram
import AmpLean.SourceHistoryCovariance

/-! Positive query-Gram limits and positive amplitudes give positive definite
population field kernels. The proof first compresses the actual same-slot
covariance bounds, then passes them through high-probability history events. -/

open MeasureTheory Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 1000000

theorem finiteSource_species_kernel_bounds {D T S : Type*}
    [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 2 ≤ p) (σ : D → S) (F : Matrix D T ℝ) (i : D)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hFL : ((Fintype.card D : ℝ)⁻¹ • (F.transpose*F)-a • (1 : Matrix T T ℝ)).PosSemidef)
    (hFU : (b • (1 : Matrix T T ℝ)-(Fintype.card D : ℝ)⁻¹ • (F.transpose*F)).PosSemidef)
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    let K : Matrix T T ℝ := fun r t => speciesCovarianceGradient γ
      (speciesQueryOverlap σ (fun u j => normalizedQueryMatrix F j u) r t) (σ i)
    (K-((p : ℝ)*γmin^2*a^(p-1)) • (1 : Matrix T T ℝ)).PosSemidef ∧
      (((p : ℝ)*γmax^2*b^(p-1)) • (1 : Matrix T T ℝ)-K).PosSemidef := by
  dsimp only
  have h := finiteSourceDiagonalCovariance_operator_bounds hp F a b ha hb hFL hFU
    (fun w => γ (σ ∘ w)) γmin γmax hmin (fun w => hγ (σ ∘ w))
  have he : (finiteSourceDiagonalCovariance F (fun w => γ (σ ∘ w))).submatrix
      (fun r : T => (r,i)) (fun r : T => (r,i)) =
      Matrix.of (fun r t => speciesCovarianceGradient γ
        (speciesQueryOverlap σ (fun u j => normalizedQueryMatrix F j u) r t) (σ i)) := by
    ext r t
    simp only [finiteSourceDiagonalCovariance, Matrix.submatrix_apply,
      sourceDiagonalCovariance_species_apply, ite_true, one_mul, Matrix.of_apply]
  have hi : Function.Injective (fun r : T => (r,i)) := fun _ _ h => congrArg Prod.fst h
  have hl := h.1.submatrix (fun r : T => (r,i))
  have hu := h.2.submatrix (fun r : T => (r,i))
  simp only [Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.sub_apply, Pi.smul_apply,
    Matrix.submatrix_one _ hi, he] at hl hu
  exact ⟨hl, hu⟩

theorem sourceFullMomentKernel_lower_bound_of_probability_limit
    {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 2 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) (s : S) [∀ n, Nonempty {i : D n // σ n i = s}]
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r)) Q)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 ≤ γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    (sourceFullMomentKernel γ Q s-((p : ℝ)*γmin^2*a^(p-1)) •
      (1 : Matrix (Option R) (Option R) ℝ)).PosSemidef := by
  have hc : Continuous (fun V : Option R → Option R → S → ℝ =>
      (sourceFullMomentKernel γ V s : Option R → Option R → ℝ)) := by
    unfold sourceFullMomentKernel speciesCovarianceGradient
    fun_prop
  have hl := probabilityLimit_continuousAt (F := Option R → Option R → ℝ) ν _ Q hQ
    (fun V => sourceFullMomentKernel γ V s) hc.continuousAt
  apply matrix_lower_bound_of_probability_limit ν _ _ hl
    (fun n => sourceQueryGramEvent (F n) a b) hbad
  intro n θ hθ
  let i : {i : D n // σ n i = s} := Classical.choice inferInstance
  simpa only [sourceFullMomentKernel, i.property] using
    (finiteSource_species_kernel_bounds hp (σ n) (F n θ) i.val a b ha hb hθ.1 hθ.2
      γ γmin γmax hmin hγ).1

theorem sourceMomentKernel_lower_bound_of_full_kernel {R S : Type*}
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {p : ℕ}
    (γ : (Fin p → S) → ℝ) (Q : Option R → Option R → S → ℝ) (s : S) (c : ℝ)
    (hG : (sourceFullMomentKernel γ Q s-c • (1 : Matrix (Option R) (Option R) ℝ)).PosSemidef) :
    (sourceMomentKernel γ Q s-c • (1 : Matrix R R ℝ)).PosSemidef := by
  have h := hG.submatrix Option.some
  simp only [Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.sub_apply, Pi.smul_apply,
    Matrix.submatrix_one _ (Option.some_injective R)] at h
  exact h

theorem source_kernels_posDef_of_probability_limit
    {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 2 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r)) Q)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbad : Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    ∀ s, (sourceFullMomentKernel γ Q s).PosDef ∧ (sourceMomentKernel γ Q s).PosDef := by
  intro s
  have h := sourceFullMomentKernel_lower_bound_of_probability_limit hp ν σ s F Q hQ
    a b ha.le (ha.le.trans hab) hbad γ γmin γmax hmin.le hγ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hc : 0 < (p : ℝ)*γmin^2*a^(p-1) := by positivity
  exact ⟨matrix_posDef_of_positive_lower_bound _ _ hc h,
    matrix_posDef_of_positive_lower_bound _ _ hc
      (sourceMomentKernel_lower_bound_of_full_kernel γ Q s _ h)⟩

theorem source_kernels_posDef_of_query_gram
    {Θ D : ℕ → Type*} {R S : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {p : ℕ} (hp : 2 ≤ p) (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (Q : Option R → Option R → S → ℝ)
    (hQ : ProbabilityLimit ν (fun n θ => speciesQueryOverlap (σ n)
      (fun r i => normalizedQueryMatrix (F n θ) i r)) Q)
    (hGram : Matrix.PosDef (fun r t => ∑ s, Q r t s))
    (γ : (Fin p → S) → ℝ) (γmin γmax : ℝ) (hmin : 0 < γmin)
    (hγ : ∀ w, γmin ≤ γ w ∧ γ w ≤ γmax) :
    ∀ s, (sourceFullMomentKernel γ Q s).PosDef ∧ (sourceMomentKernel γ Q s).PosDef := by
  have hsum := probabilityLimit_continuousAt (F := Option R → Option R → ℝ) ν _ Q hQ
    (fun V : Option R → Option R → S → ℝ => fun r t => ∑ s, V r t s)
    (show Continuous (fun V : Option R → Option R → S → ℝ => fun r t => ∑ s, V r t s)
      from by fun_prop).continuousAt
  have hG : ProbabilityLimit (E := Option R → Option R → ℝ) ν
      (fun n θ => (Fintype.card (D n) : ℝ)⁻¹ • ((F n θ).transpose*F n θ))
      (fun r t => ∑ s, Q r t s) := by
    convert hsum using 1
    funext n θ r t
    exact normalized_query_gram_species_sum (σ n) (F n θ) r t
  obtain ⟨a,b,ha,hab,hbad⟩ := sourceQueryGram_bad_probability_limit ν F _ hG hGram
  exact source_kernels_posDef_of_probability_limit hp ν σ F Q hQ a b ha hab hbad
    γ γmin γmax hmin hγ

end AmpLean
