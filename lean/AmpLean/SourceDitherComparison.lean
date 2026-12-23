import AmpLean.SourceHistoryComparison
import AmpLean.SourceDitherPath

/-! Zero dither is exactly the original path after forgetting the auxiliary
static coordinates. Positive dither changes each actual query by its assigned
Gaussian column, in addition to the difference in the preceding fields. -/

open scoped NNReal

namespace AmpLean
set_option maxHeartbeats 1500000

def gaussianHistoryMapInitial {Θ Ξ D : Type} (a : Θ → Ξ) :
    (t : ℕ) → GaussianHistory Θ D t → GaussianHistory Ξ D t
  | 0 => a
  | t+1 => fun θ => (gaussianHistoryMapInitial a t θ.1,θ.2)

theorem gaussianHistoryInitial_map {Θ Ξ D : Type} (a : Θ → Ξ)
    (t : ℕ) (θ : GaussianHistory Θ D t) :
    gaussianHistoryInitial t (gaussianHistoryMapInitial a t θ) = a (gaussianHistoryInitial t θ) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih θ.1

theorem sourceCausalRawRows_mapInitial {Θ Ξ D : Type} (a : Θ → Ξ)
    (t : ℕ) (θ : GaussianHistory Θ D t) :
    sourceCausalRawRows t (gaussianHistoryMapInitial a t θ) = sourceCausalRawRows t θ := by
  have hresp : gaussianHistoryResponses t (gaussianHistoryMapInitial a t θ) =
      gaussianHistoryResponses t θ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      ext r
      cases r with
      | inl r => exact congrFun (ih θ.1) r
      | inr i => rfl
  ext i r
  exact congrFun hresp (sourceStackRowEquiv D t (r,i))

theorem sourceHistoryQueries_mapInitial {Θ Ξ D : Type} (a : Θ → Ξ)
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (g : (t : ℕ) → GaussianHistory Ξ D t → D → ℝ)
    (hfg : ∀ t θ, f t θ = g t (gaussianHistoryMapInitial a t θ))
    (t : ℕ) (θ : GaussianHistory Θ D t) :
    sourceHistoryQueries f t θ = sourceHistoryQueries g t (gaussianHistoryMapInitial a t θ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i r
    cases r with
    | inl r => exact congrFun (congrFun (ih θ.1) i) r
    | inr u => exact congrFun (hfg t θ.1) i

theorem sourceCorrectedPath_mapInitial {Θ Ξ D S : Type}
    [Fintype D] [DecidableEq D] {p : ℕ} (a : Θ → Ξ)
    (f : (t : ℕ) → GaussianHistory Θ D t → D → ℝ)
    (g : (t : ℕ) → GaussianHistory Ξ D t → D → ℝ)
    (hfg : ∀ t θ, f t θ = g t (gaussianHistoryMapInitial a t θ))
    (σ : D → S) (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e : Θ) (t : ℕ) :
    gaussianHistoryMapInitial a t (sourceCorrectedPath f σ β γ G e t) =
      sourceCorrectedPath g σ β γ G (a e) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (gaussianHistoryMapInitial a t (sourceCorrectedPath f σ β γ G e t),_) = (_, _)
    apply Prod.ext
    · exact ih
    · change sourceCorrectedResponse f σ β γ G t (sourceCorrectedPath f σ β γ G e t) =
        sourceCorrectedResponse g σ β γ G t (sourceCorrectedPath g σ β γ G (a e) t)
      unfold sourceCorrectedResponse sourceCausalReaction
      rw [hfg, sourceHistoryQueries_mapInitial a f g hfg, ih]

theorem sourceDitherHistoryRow_base {Θ D S : Type} {C : S → Type*}
    [∀ s, Fintype (C s)] (e : (s : S) → Θ → D → C s → ℝ)
    (T t : ℕ) (s : S) (θ : GaussianHistory (Θ × (D → Fin (T+1) → ℝ)) D t) (i : D) :
    euclideanDitherBase (C s) (Fin (T+1)) (GaussianStackIndex Unit t)
      (sourceHistoryRow (sourceDitherStaticRows (Fin (T+1)) e) s t θ i) =
        sourceHistoryRow e s t (gaussianHistoryMapInitial Prod.fst t θ) i := by
  ext u
  cases u with
  | inl c =>
    change e s (gaussianHistoryInitial t θ).1 i c =
      e s (gaussianHistoryInitial t (gaussianHistoryMapInitial Prod.fst t θ)) i c
    rw [gaussianHistoryInitial_map]
  | inr r =>
    change sourceCausalRawRows t θ i r =
      sourceCausalRawRows t (gaussianHistoryMapInitial Prod.fst t θ) i r
    rw [sourceCausalRawRows_mapInitial]

theorem sourceFixedDitherQueries_zero {Θ D S : Type} {C : S → Type*}
    [∀ s, Fintype (C s)] (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T t : ℕ) (θ : GaussianHistory (Θ × (D → Fin (T+1) → ℝ)) D t) :
    sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0) t θ =
      sourceRowQueries e σ φ t (gaussianHistoryMapInitial Prod.fst t θ) := by
  funext i
  simp only [sourceRowQueries, sourceFixedDitherMaps, sourceDitherRowMap,
    Real.sqrt_zero, zero_mul, add_zero, sourceDitherHistoryRow_base]

theorem sourceFixedDitherPath_zero {Θ D S : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [∀ s, Fintype (C s)] {p : ℕ}
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (β : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (γ G : (Fin p → D) → ℝ) (e0 : Θ) (z : D → Fin (T+1) → ℝ) (t : ℕ) :
    gaussianHistoryMapInitial Prod.fst t
      (sourceCorrectedPath (sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ
        (sourceFixedDitherMaps φ T 0)) σ β γ G (e0,z) t) =
      sourceCorrectedPath (sourceRowQueries e σ φ) σ β γ G e0 t :=
  sourceCorrectedPath_mapInitial Prod.fst _ _ (sourceFixedDitherQueries_zero e σ φ T)
    σ β γ G (e0,z) t

theorem sourceFixedDitherQueries_add {Θ D S : Type} {C : S → Type*}
    [∀ s, Fintype (C s)] (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T t : ℕ) (δ : ℝ) (θ : GaussianHistory (Θ × (D → Fin (T+1) → ℝ)) D t) :
    sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ) t θ =
      sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0) t θ +
        (fun i => Real.sqrt δ*(gaussianHistoryInitial t θ).2 i (sourceDitherTime T t none)) := by
  ext i
  simp only [sourceRowQueries, sourceFixedDitherMaps, sourceDitherRowMap,
    Real.sqrt_zero, zero_mul, add_zero, Pi.add_apply]
  rfl

theorem sourceFixedDitherQueries_sub_bound {Θ D S : Type} {C : S → Type*}
    [Fintype D] [∀ s, Fintype (C s)]
    (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T t : ℕ) (δ : ℝ)
    (θ θ' : GaussianHistory (Θ × (D → Fin (T+1) → ℝ)) D t) (K : ℝ≥0) (Dnoise : ℝ)
    (hφ : ∀ s, LipschitzWith K (sourceFixedDitherMaps φ T 0 t s none))
    (he : gaussianHistoryInitial t θ = gaussianHistoryInitial t θ')
    (hz : ‖sourceNormalizedVector (fun i =>
      (gaussianHistoryInitial t θ').2 i (sourceDitherTime T t none))‖ ≤ Dnoise) :
    ‖sourceNormalizedVector
      (sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0) t θ -
       sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ) t θ')‖ ≤
      (K : ℝ)*sourceHistoryFieldError t θ θ' + Real.sqrt δ*Dnoise := by
  rw [sourceFixedDitherQueries_add e σ φ T t δ θ', sub_add_eq_sub_sub, sourceNormalizedVector_sub]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact sourceRowQueries_sub_bound (sourceDitherStaticRows (Fin (T+1)) e) σ
      (sourceFixedDitherMaps φ T 0) t θ θ' K hφ he
  · apply le_trans (sourceNormalizedVector_pointwise_bound _
      (fun i => (gaussianHistoryInitial t θ').2 i (sourceDitherTime T t none)) (Real.sqrt δ)
      (Real.sqrt_nonneg _) (fun i => by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]))
    exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end AmpLean
