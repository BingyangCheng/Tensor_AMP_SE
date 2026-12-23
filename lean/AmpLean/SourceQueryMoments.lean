import AmpLean.LipschitzProductMoments
import AmpLean.SourceSpeciesRows
import AmpLean.SourceOnsagerAlgebra

/-! Weighted query and query/field moments follow from the old PL(2) row
law. Finite species proportions are retained until the probability limit. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem speciesInner_subtype_sum {D S : Type*} [Fintype D] [DecidableEq S]
    (σ : D → S) (s : S) (x y : D → ℝ) :
    speciesInner σ s x y = ∑ i : {i : D // σ i = s}, x i*y i := by
  rw [speciesInner, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem normalized_species_cross_average {D T U S : Type*}
    [Fintype D] [DecidableEq D] [Fintype T] [Fintype U] [Fintype S] [DecidableEq S]
    (σ : D → S) (s : S) [Nonempty {i : D // σ i = s}]
    (F : Matrix D T ℝ) (G : Matrix D U ℝ) (t : T) (u : U) :
    speciesInner σ s (fun i => normalizedQueryMatrix F i t)
      (fun i => normalizedQueryMatrix G i u) =
    sourceSpeciesProportion σ s * finiteRowAverage
      (fun i : {i : D // σ i = s} => F i t*G i u) := by
  have hs : (Fintype.card {i : D // σ i = s} : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [normalizedQueryMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [speciesInner_scale, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    speciesInner_subtype_sum, sourceSpeciesProportion_eq_card, finiteRowAverage]
  simp only [div_eq_mul_inv]
  calc
    _ = (Fintype.card D : ℝ)⁻¹ *
        (((Fintype.card {i : D // σ i = s} : ℝ) *
          (Fintype.card {i : D // σ i = s} : ℝ)⁻¹) *
          ∑ i : {i : D // σ i = s}, F i t*G i u) := by
      rw [mul_inv_cancel₀ hs, one_mul]
    _ = _ := by ring

theorem normalized_species_matrix_moments_of_pl2 {Θ D : ℕ → Type*} {T U S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype T] [Fintype U] [Fintype S] [DecidableEq S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (φ : (s : S) → T → E s → ℝ) (ψ : (s : S) → U → E s → ℝ)
    (Lφ : S → T → ℝ≥0) (Lψ : S → U → ℝ≥0)
    (hφ : ∀ s t, LipschitzWith (Lφ s t) (φ s t))
    (hψ : ∀ s u, LipschitzWith (Lψ s u) (ψ s u))
    (F : (n : ℕ) → Θ n → Matrix (D n) T ℝ)
    (G : (n : ℕ) → Θ n → Matrix (D n) U ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) t, F n θ i t = φ s t (H s n θ i))
    (hG : ∀ s n θ (i : {i : D n // σ n i = s}) u, G n θ i u = ψ s u (H s n θ i))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ProbabilityLimit ν (fun n θ t u s => speciesInner (σ n) s
      (fun i => normalizedQueryMatrix (F n θ) i t)
      (fun i => normalizedQueryMatrix (G n θ) i u))
      (fun t u s => lam s * ∫ x, φ s t x*ψ s u x ∂ρ s) := by
  apply probabilityLimit_pi (R := T) (E := U → S → ℝ)
  intro t
  apply probabilityLimit_pi (R := U) (E := S → ℝ)
  intro u
  apply probabilityLimit_pi (R := S) (E := ℝ)
  intro s
  have hm := PseudoLipschitzTwoRowLimit.lipschitz_product ν (H s) (ρ s) (hrow s)
    (hφ s t) (hψ s u)
  have hp := probabilityLimit_deterministic ν _ (lam s) (hprop s)
  have h := probabilityLimit_continuousAt ν _ _ (probabilityLimit_prod ν _ _ _ _ hp hm)
    (fun z : ℝ×ℝ => z.1*z.2) (by fun_prop)
  convert h using 1
  funext n θ
  rw [normalized_species_cross_average]
  congr 1
  apply congrArg finiteRowAverage
  funext i
  rw [hF s, hG s]

theorem source_query_moments_of_pl2 {Θ D : ℕ → Type*} {R S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (φ : (s : S) → Option R → E s → ℝ) (ψ : (s : S) → R → E s → ℝ)
    (Lφ : S → Option R → ℝ≥0) (Lψ : S → R → ℝ≥0)
    (hφ : ∀ s t, LipschitzWith (Lφ s t) (φ s t))
    (hψ : ∀ s u, LipschitzWith (Lψ s u) (ψ s u))
    (F : (n : ℕ) → Θ n → Matrix (D n) (Option R) ℝ)
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) t, F n θ i t = φ s t (H s n θ i))
    (hW : ∀ s n θ (i : {i : D n // σ n i = s}) u, W n θ i u = ψ s u (H s n θ i))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ProbabilityLimit ν (fun n θ =>
      (speciesQueryOverlap (σ n) (fun t i => normalizedQueryMatrix (F n θ) i t),
       sourceFieldCross (σ n) (fun t i => normalizedQueryMatrix (F n θ) i t)
         (fun ri => normalizedQueryMatrix (W n θ) ri.2 ri.1)))
      ((fun t u s => lam s * ∫ x, φ s t x*φ s u x ∂ρ s),
       (fun s t u => lam s * ∫ x, φ s t x*ψ s u x ∂ρ s)) := by
  have hQ := normalized_species_matrix_moments_of_pl2 ν σ H ρ hrow φ φ Lφ Lφ hφ hφ
    F F hF hF lam hprop
  have hJ := normalized_species_matrix_moments_of_pl2 ν σ H ρ hrow φ ψ Lφ Lψ hφ hψ
    F W hF hW lam hprop
  have hJ' := probabilityLimit_continuousAt (F := S → Option R → R → ℝ) ν _ _ hJ
    (fun V : Option R → R → S → ℝ => fun s t u => V t u s)
    (show Continuous (fun V : Option R → R → S → ℝ => fun s t u => V t u s) from by
      fun_prop).continuousAt
  exact probabilityLimit_prod ν _ _ _ _ hQ hJ'

theorem normalized_query_gram_species_sum {D T S : Type*}
    [Fintype D] [DecidableEq D] [Fintype T] [Fintype S] [DecidableEq S]
    (σ : D → S) (F : Matrix D T ℝ) (t u : T) :
    ((Fintype.card D : ℝ)⁻¹ • (F.transpose*F)) t u =
      ∑ s : S, speciesQueryOverlap σ (fun r i => normalizedQueryMatrix F i r) t u s := by
  classical
  rw [← normalizedQueryMatrix_gram]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, speciesQueryOverlap, one_mul] using
    species_weighted_sum σ (fun _ => 1)
      (fun i => normalizedQueryMatrix F i t) (fun i => normalizedQueryMatrix F i u)

theorem source_query_gram_limit_of_pl2 {Θ D : ℕ → Type*} {T S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype T] [Fintype S] [DecidableEq S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (φ : (s : S) → T → E s → ℝ) (Lφ : S → T → ℝ≥0)
    (hφ : ∀ s t, LipschitzWith (Lφ s t) (φ s t))
    (F : (n : ℕ) → Θ n → Matrix (D n) T ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) t, F n θ i t = φ s t (H s n θ i))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ProbabilityLimit (E := T → T → ℝ) ν
      (fun n θ => (Fintype.card (D n) : ℝ)⁻¹ • ((F n θ).transpose*F n θ))
      (fun t u => ∑ s, lam s * ∫ x, φ s t x*φ s u x ∂ρ s) := by
  have hQ := normalized_species_matrix_moments_of_pl2 ν σ H ρ hrow φ φ Lφ Lφ hφ hφ
    F F hF hF lam hprop
  have h := probabilityLimit_continuousAt (F := T → T → ℝ) ν _ _ hQ
    (fun Q : T → T → S → ℝ => fun t u => ∑ s, Q t u s)
    (show Continuous (fun Q : T → T → S → ℝ => fun t u => ∑ s, Q t u s) from by
      fun_prop).continuousAt
  convert h using 1
  funext n θ t u
  exact normalized_query_gram_species_sum (σ n) (F n θ) t u

theorem source_field_energy_limit_of_pl2 {Θ D : ℕ → Type*} {R S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [Fintype S] [DecidableEq S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (ψ : (s : S) → R → E s → ℝ) (Lψ : S → R → ℝ≥0)
    (hψ : ∀ s u, LipschitzWith (Lψ s u) (ψ s u))
    (W : (n : ℕ) → Θ n → Matrix (D n) R ℝ)
    (hW : ∀ s n θ (i : {i : D n // σ n i = s}) u, W n θ i u = ψ s u (H s n θ i))
    (lam : S → ℝ)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s))) :
    ProbabilityLimit ν (fun n θ => ∑ ri : R×D n, (normalizedQueryMatrix (W n θ) ri.2 ri.1)^2)
      (∑ r, ∑ s, lam s * ∫ x, (ψ s r x)^2 ∂ρ s) := by
  classical
  have hG := source_query_gram_limit_of_pl2 ν σ H ρ hrow ψ Lψ hψ W hW lam hprop
  have h := probabilityLimit_continuousAt (E := R → R → ℝ) ν _ _ hG
    (fun G : R → R → ℝ => ∑ r, G r r)
    (show Continuous (fun G : R → R → ℝ => ∑ r, G r r) from by fun_prop).continuousAt
  convert h using 1
  · funext n θ
    rw [← normalizedQueryMatrix_gram]
    simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  · simp only [pow_two]

end AmpLean
