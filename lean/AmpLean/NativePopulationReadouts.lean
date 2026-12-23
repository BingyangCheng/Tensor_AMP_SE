import AmpLean.NativeMatrixOperator
import AmpLean.NativePSDRowMaps
import AmpLean.NativeHistoryCovariance
import AmpLean.GaussianWassersteinCoupling
import AmpLean.GaussianHistoryPrefix

/-! Native representative rows as explicit readouts of a planted--initial
pair and a centered Gaussian field history. Fixed covariance inputs make
every iterate readout Lipschitz under the original local PSD regularity.
No population moment identity or SE convergence is assumed here. -/

open MeasureTheory
open scoped NNReal
namespace AmpLean
set_option maxHeartbeats 2400000

abbrev NativePopulationIndex (P : Type*) (t : ℕ) := (P ⊕ P) ⊕ (Fin t × P)

noncomputable def nativeCoordinateProjection {A B : Type*} [Fintype A] [Fintype B]
    (ι : A → B) : EuclideanSpace ℝ B →L[ℝ] EuclideanSpace ℝ A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (A → ℝ)).symm (fun a => x (ι a))
      map_add' := by intro x y; ext a; rfl
      map_smul' := by intro c x; ext a; rfl }

theorem nativeCoordinateProjection_apply {A B : Type*} [Fintype A] [Fintype B]
    (ι : A → B) (x : EuclideanSpace ℝ B) (a : A) :
    nativeCoordinateProjection ι x a = x (ι a) := rfl

noncomputable def nativePopulationPlanted {P : Type*} [Fintype P] (t : ℕ) :
    EuclideanSpace ℝ (NativePopulationIndex P t) →L[ℝ] EuclideanSpace ℝ P :=
  nativeCoordinateProjection (fun p => Sum.inl (Sum.inl p))

noncomputable def nativePopulationInitial {P : Type*} [Fintype P] (t : ℕ) :
    EuclideanSpace ℝ (NativePopulationIndex P t) →L[ℝ] EuclideanSpace ℝ P :=
  nativeCoordinateProjection (fun p => Sum.inl (Sum.inr p))

noncomputable def nativePopulationField {P : Type*} [Fintype P]
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (t : ℕ) (s : Fin t) :
    EuclideanSpace ℝ (NativePopulationIndex P t) →L[ℝ] EuclideanSpace ℝ P :=
  (nativeMatrixOperator (Θ s)).comp (nativePopulationPlanted t) +
    nativeCoordinateProjection (fun p => Sum.inr (s,p))

theorem nativePopulationField_apply {P : Type*} [Fintype P]
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (t : ℕ) (s : Fin t)
    (x : EuclideanSpace ℝ (NativePopulationIndex P t)) (p : P) :
    nativePopulationField Θ t s x p =
      (∑ a, x (Sum.inl (Sum.inl a))*Θ s (a,p)) + x (Sum.inr (s,p)) := by
  simp only [nativePopulationField, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, PiLp.add_apply, nativeMatrixOperator_apply,
    nativePopulationPlanted, nativeCoordinateProjection_apply]

noncomputable def nativePopulationIterate {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P)
    (t : ℕ) (s : Fin (t+1)) (x : EuclideanSpace ℝ (NativePopulationIndex P t)) :
    EuclideanSpace ℝ P :=
  if hs : s.val = 0 then nativePopulationInitial t x else
    f (s.val-1) (nativePopulationField Θ t ⟨s.val-1,by omega⟩ x) (K (s.val-1))

theorem nativePopulationIterate_zero {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (t : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P t)) :
    nativePopulationIterate f Θ K t ⟨0,by omega⟩ x = nativePopulationInitial t x := by
  exact dif_pos rfl

theorem nativePopulationIterate_succ {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (t : ℕ)
    (s : Fin t) (x : EuclideanSpace ℝ (NativePopulationIndex P t)) :
    nativePopulationIterate f Θ K t ⟨s.val+1,by omega⟩ x =
      f s (nativePopulationField Θ t s x) (K s) := by
  simp only [nativePopulationIterate, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, not_false_eq_true, dif_neg]

theorem nativeRowMap_fixed_lipschitz {P : Type*} [Fintype P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (hf : NativeRowMapRegular f) (K : NativeCovariance P) :
    ∃ L : ℝ≥0, LipschitzWith L (fun b => f b K) := by
  obtain ⟨L,hL⟩ := hf ‖K.val‖ (norm_nonneg _)
  refine ⟨⟨L,hL.constant_nonneg⟩,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro b c
  simpa only [dist_eq_norm] using hL.field_bound b c K le_rfl

theorem nativePopulationIterate_lipschitz {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (t : ℕ)
    (hf : ∀ s < t, NativeRowMapRegular (f s)) (s : Fin (t+1)) :
    ∃ L : ℝ≥0, LipschitzWith L (nativePopulationIterate f Θ K t s) := by
  by_cases hs : s.val = 0
  · have he : nativePopulationIterate f Θ K t s =
        fun x => nativePopulationInitial (P := P) t x := by
      funext x
      exact dif_pos hs
    rw [he]
    exact ⟨‖nativePopulationInitial (P := P) t‖₊,
      (nativePopulationInitial (P := P) t).lipschitz⟩
  · let r : Fin t := ⟨s.val-1,by omega⟩
    have he : nativePopulationIterate f Θ K t s =
        fun x => f r.val (nativePopulationField Θ t r x) (K r.val) := by
      funext x
      exact dif_neg hs
    rw [he]
    obtain ⟨L,hL⟩ := nativeRowMap_fixed_lipschitz (f r.val) (hf _ r.isLt) (K r.val)
    exact ⟨L*‖nativePopulationField Θ t r‖₊,
      hL.comp (nativePopulationField Θ t r).lipschitz⟩

theorem nativePopulationIterate_coordinate_lipschitz {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (t : ℕ)
    (hf : ∀ s < t, NativeRowMapRegular (f s)) (s : Fin (t+1)) (p : P) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x => nativePopulationIterate f Θ K t s x p) := by
  obtain ⟨L,hL⟩ := nativePopulationIterate_lipschitz f Θ K t hf s
  refine ⟨L,?_⟩
  simpa only [one_mul] using (euclidean_coordinate_lipschitz p).comp hL

end AmpLean
