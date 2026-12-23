import AmpLean.SourcePopulationTableControls
import AmpLean.NestedRowCoupling
import AmpLean.RowLawProjection

/-! Actual full rows after forgetting auxiliary dither coordinates. The
species comparison keeps the total/species dimension ratio explicit. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 2000000

noncomputable def sourcePathRow {Θ D S : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e0 : Θ) (T : ℕ) (s : S) (i : D) :=
  sourceHistoryRow e s T (sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 T) i

noncomputable def sourceProjectedDitherPathRow {Θ D S : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (T : ℕ) (e0 : Θ)
    (z : D → Fin (T+1) → ℝ) (δ : ℝ) (s : S) (i : D) :=
  euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit T)
    (sourceHistoryRow (sourceDitherStaticRows (Fin (T+1)) e) s T
      (sourceCorrectedPath (sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ
        (sourceFixedDitherMaps φ T δ)) σ β γ G (e0,z) T) i)

theorem sourceHistoryFieldError_mapInitial {Θ Ξ D : Type} [Fintype D]
    (a : Θ → Ξ) (T : ℕ) (θ θ' : GaussianHistory Θ D T) :
    sourceHistoryFieldError T (gaussianHistoryMapInitial a T θ)
      (gaussianHistoryMapInitial a T θ') = sourceHistoryFieldError T θ θ' := by
  simp only [sourceHistoryFieldError, sourceCausalRawRows_mapInitial]

theorem sourceHistoryRow_subarray_bound {Θ D U S : Type} {C : S → Type*}
    [Fintype D] [Nonempty D] [Fintype U] [Nonempty U] [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → D → C s → ℝ) (s : S)
    (ι : U → D) (hι : Function.Injective ι)
    (T : ℕ) (θ θ' : GaussianHistory Θ D T)
    (he : gaussianHistoryInitial T θ = gaussianHistoryInitial T θ') :
    finiteRowAverage (fun i => ‖sourceHistoryRow e s T θ (ι i) -
      sourceHistoryRow e s T θ' (ι i)‖^2) ≤
      ((Fintype.card D : ℝ)/Fintype.card U)*(sourceHistoryFieldError T θ θ')^2 := by
  let x := fun i => ‖sourceHistoryRow e s T θ i-sourceHistoryRow e s T θ' i‖
  have hnorm : ‖sourceNormalizedVector x‖ ≤ sourceHistoryFieldError T θ θ' :=
    sourceHistoryRow_sub_bound e (fun _ => s) T θ θ' he
  have hsquare : ‖sourceNormalizedVector x‖^2 ≤ (sourceHistoryFieldError T θ θ')^2 :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr hnorm
  have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hu : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card U : ℝ)⁻¹ * ∑ i : D, (x i)^2 :=
      mul_le_mul_of_nonneg_left (subarray_square_sum_le ι hι x) (by positivity)
    _ = ((Fintype.card D : ℝ)/Fintype.card U)*‖sourceNormalizedVector x‖^2 := by
      rw [sourceNormalizedVector_norm_sq]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (by positivity)

theorem sourceDitherPathRow_error_bound {Θ D S J : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (e0 : Θ) (z : D → Fin (T+1) → ℝ) (ε δ τ : ℝ)
    (s : S) [Nonempty {i : D // σ i = s}] :
    finiteRowAverage (fun i : {i : D // σ i = s} =>
      ‖sourcePathRow e σ φ β (fun w => γ (κ w)) G e0 T s i -
        sourceProjectedDitherPathRow e σ φ β'
          (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G T e0 z δ s i‖^2) ≤
      ((Fintype.card D : ℝ)/Fintype.card {i : D // σ i = s}) *
        (sourceDitherPathError e σ φ T β β' κ γ G e0 z ε δ τ)^2 := by
  let f0 := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0)
  let fd := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ)
  let θ0 := sourceCorrectedPath f0 σ β (fun w => γ (κ w)) G (e0,z) T
  let θd := sourceCorrectedPath fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z) T
  have he : gaussianHistoryInitial T (gaussianHistoryMapInitial Prod.fst T θ0) =
      gaussianHistoryInitial T (gaussianHistoryMapInitial Prod.fst T θd) := by
    simp only [gaussianHistoryInitial_map, θ0, θd, sourceCorrectedPath_initial]
  have hb := sourceHistoryRow_subarray_bound e s
    (fun i : {i : D // σ i = s} => i.val) Subtype.val_injective T
    (gaussianHistoryMapInitial Prod.fst T θ0) (gaussianHistoryMapInitial Prod.fst T θd) he
  have h0 : gaussianHistoryMapInitial Prod.fst T θ0 =
      sourceCorrectedPath (sourceRowQueries e σ φ) σ β (fun w => γ (κ w)) G e0 T :=
    sourceFixedDitherPath_zero e σ φ β (fun w => γ (κ w)) G e0 z T
  rw [sourceHistoryFieldError_mapInitial, h0] at hb
  have hfield := (sourceHistoryError_bounds f0 fd T θ0 θd).2.1
  have hsquare : (sourceHistoryFieldError T θ0 θd)^2 ≤
      (sourceDitherPathError e σ φ T β β' κ γ G e0 z ε δ τ)^2 :=
    (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (sourceHistoryError_bounds f0 fd T θ0 θd).1).mpr hfield
  calc
    _ ≤ ((Fintype.card D : ℝ)/Fintype.card {i : D // σ i = s}) *
        (sourceHistoryFieldError T θ0 θd)^2 := by
      simpa only [sourcePathRow, sourceProjectedDitherPathRow, sourceDitherHistoryRow_base,
        θd, fd] using hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (by positivity)

theorem sourceCorrectedPath_eq_observed_sample {Ω Θ D S : Type}
    [Fintype D] [DecidableEq D] {p : ℕ}
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ : (Fin p → D) → ℝ) (e : Ω → Θ) (G : Ω → (Fin p → D) → ℝ)
    (T : ℕ) (ω : Ω) :
    sourceCorrectedPath f σ β γ (G ω) (e ω) T =
      rawToCorrected (sourceCausalReaction f σ β) T
        (gaussianObservedHistory (sourceCausalQueries (sourceCausalReactionQueries f σ β) γ)
          e G T ω) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change (sourceCorrectedPath f σ β γ (G ω) (e ω) T,
      sourceCorrectedResponse f σ β γ (G ω) T (sourceCorrectedPath f σ β γ (G ω) (e ω) T)) = _
    rw [ih]
    exact (sourceCorrectedResponse_history_update f σ β γ e G T ω).symm

end AmpLean
