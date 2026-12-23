import AmpLean.SourceQueryReadouts

/-! A causal family of old and new queries is constructed from its actual
new queries. The old-query prefix condition, genuine derivatives, and
regularity follow from this construction rather than being extra inputs. -/

open MeasureTheory
open scoped NNReal
namespace AmpLean
set_option maxHeartbeats 2200000
section Lift
variable {S : Type} {C : S → Type*} [∀ s, Fintype (C s)]
    (q : (t : ℕ) → (s : S) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (dq : (t : ℕ) → (s : S) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ)

noncomputable def sourceQueryFamilyLift :
    (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ
  | 0 => fun s l => match l with
    | none => q 0 s
    | some r => r.elim
  | t+1 => fun s l => match l with
    | none => q (t+1) s
    | some (Sum.inl r) => fun x => sourceQueryFamilyLift t s (some r)
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x)
    | some (Sum.inr _) => fun x => sourceQueryFamilyLift t s none
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x)

noncomputable def sourceQueryDerivativeLift :
    (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) →
      (GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ
  | 0 => fun s l => match l with
    | none => dq 0 s
    | some r => r.elim
  | t+1 => fun s l => match l with
    | none => dq (t+1) s
    | some (Sum.inl r) => fun x => (sourceQueryDerivativeLift t s (some r)
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x)).comp (historyFieldRestrict Sum.inl)
    | some (Sum.inr _) => fun x => (sourceQueryDerivativeLift t s none
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x)).comp (historyFieldRestrict Sum.inl)

theorem sourceQueryFamilyLift_new (t : ℕ) (s : S) :
    sourceQueryFamilyLift q t s none = q t s := by cases t <;> rfl

theorem sourceQueryDerivativeLift_new (t : ℕ) (s : S) :
    sourceQueryDerivativeLift dq t s none = dq t s := by cases t <;> rfl

theorem sourceQueryFamilyLift_prefix (t : ℕ) (s : S)
    (l : Option (GaussianStackIndex Unit t))
    (x : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit (t+1))) :
    sourceQueryFamilyLift q (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
      sourceQueryFamilyLift q t s l
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x) := by
  cases l <;> rfl

theorem sourceQueryDerivativeLift_prefix (t : ℕ) (s : S)
    (l : Option (GaussianStackIndex Unit t))
    (x : EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit (t+1))) :
    sourceQueryDerivativeLift dq (t+1) s (some (sourceNewQueryIndex (GaussianStackIndex Unit t) l)) x =
      (sourceQueryDerivativeLift dq t s l
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x)).comp
        (historyFieldRestrict (R := GaussianStackIndex Unit t)
          (T := GaussianStackIndex Unit (t+1)) Sum.inl) := by
  cases l <;> rfl

theorem sourceQueryFamilyLift_hasFDerivAt
    (hd : ∀ t s e w, HasFDerivAt
      (fun v => q t s (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (e,v)))
      (dq t s (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (e,w))) w)
    (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t))
    (e : C s → ℝ) (w : GaussianStackIndex Unit t → ℝ) :
    HasFDerivAt
      (fun v => sourceQueryFamilyLift q t s l
        (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (e,v)))
      (sourceQueryDerivativeLift dq t s l
        (euclideanHistoryEquiv (C s) (GaussianStackIndex Unit t) (e,w))) w := by
  induction t with
  | zero =>
    cases l with
    | none => exact hd 0 s e w
    | some r => exact r.elim
  | succ t ih =>
    cases l with
    | none => exact hd (t+1) s e w
    | some r =>
      obtain ⟨l,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective r
      have h := (ih l (historyFieldRestrict Sum.inl w)).comp w
        (historyFieldRestrict (R := GaussianStackIndex Unit t)
          (T := GaussianStackIndex Unit (t+1)) Sum.inl).hasFDerivAt
      simpa only [sourceQueryFamilyLift_prefix,sourceQueryDerivativeLift_prefix,
        ContinuousLinearMap.comp_apply] using h

theorem sourceQueryFamilyLift_lipschitz
    (hq : ∀ t s, ∃ A, LipschitzWith A (q t s))
    (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) :
    ∃ A, LipschitzWith A (sourceQueryFamilyLift q t s l) := by
  induction t with
  | zero =>
    cases l with
    | none => exact hq 0 s
    | some r => exact r.elim
  | succ t ih =>
    cases l with
    | none => exact hq (t+1) s
    | some r =>
      obtain ⟨l,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective r
      obtain ⟨A,hA⟩ := ih l
      let U := euclideanHistoryRestrictCLM (C s) (GaussianStackIndex Unit t)
        (GaussianStackIndex Unit (t+1)) Sum.inl
      refine ⟨A*‖U‖₊,?_⟩
      change LipschitzWith _ (fun x => sourceQueryFamilyLift q (t+1) s (some _) x)
      simpa only [sourceQueryFamilyLift_prefix,U,euclideanHistoryRestrictCLM,
        LinearMap.coe_toContinuousLinearMap,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_def] using
        hA.comp U.lipschitz

theorem sourceQueryDerivativeLift_lipschitz
    (hdq : ∀ t s, ∃ A, LipschitzWith A (dq t s))
    (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) :
    ∃ A, LipschitzWith A (sourceQueryDerivativeLift dq t s l) := by
  induction t with
  | zero =>
    cases l with
    | none => exact hdq 0 s
    | some r => exact r.elim
  | succ t ih =>
    cases l with
    | none => exact hdq (t+1) s
    | some r =>
      obtain ⟨l,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective r
      obtain ⟨A,hA⟩ := ih l
      let U := euclideanHistoryRestrictCLM (C s) (GaussianStackIndex Unit t)
        (GaussianStackIndex Unit (t+1)) Sum.inl
      let V : ((GaussianStackIndex Unit t → ℝ) →L[ℝ] ℝ) →L[ℝ]
          ((GaussianStackIndex Unit (t+1) → ℝ) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (GaussianStackIndex Unit (t+1) → ℝ)
          (GaussianStackIndex Unit t → ℝ) ℝ).flip (historyFieldRestrict Sum.inl)
      refine ⟨‖V‖₊*(A*‖U‖₊),?_⟩
      change LipschitzWith _ (fun x => sourceQueryDerivativeLift dq (t+1) s (some _) x)
      simpa only [sourceQueryDerivativeLift_prefix,U,euclideanHistoryRestrictCLM,
        V,LinearMap.coe_toContinuousLinearMap,LinearMap.coe_mk,AddHom.coe_mk,
        ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,Function.comp_def] using
        V.lipschitz.comp (hA.comp U.lipschitz)

theorem sourceQueryDerivativeLift_bound
    (hdq : ∀ t s, ∃ B : ℝ≥0, ∀ x, ‖dq t s x‖₊ ≤ B)
    (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) :
    ∃ B : ℝ≥0, ∀ x, ‖sourceQueryDerivativeLift dq t s l x‖₊ ≤ B := by
  induction t with
  | zero =>
    cases l with
    | none => exact hdq 0 s
    | some r => exact r.elim
  | succ t ih =>
    cases l with
    | none => exact hdq (t+1) s
    | some r =>
      obtain ⟨l,rfl⟩ := (sourceNewQueryIndex (GaussianStackIndex Unit t)).surjective r
      obtain ⟨B,hB⟩ := ih l
      let V := historyFieldRestrict (R := GaussianStackIndex Unit t)
        (T := GaussianStackIndex Unit (t+1)) Sum.inl
      refine ⟨B*‖V‖₊,fun x => ?_⟩
      rw [sourceQueryDerivativeLift_prefix]
      have h := (sourceQueryDerivativeLift dq t s l
        (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
          (GaussianStackIndex Unit (t+1)) Sum.inl x)).opNorm_comp_le V
      have hc := h.trans (mul_le_mul_of_nonneg_right
        (show ‖sourceQueryDerivativeLift dq t s l
          (euclideanHistoryRestrict (C s) (GaussianStackIndex Unit t)
            (GaussianStackIndex Unit (t+1)) Sum.inl x)‖ ≤ (B : ℝ) by
          exact_mod_cast hB _) (norm_nonneg V))
      exact_mod_cast hc

theorem sourceQueryFamilyLift_measurable
    (hq : ∀ t s, ∃ A, LipschitzWith A (q t s))
    (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) :
    Measurable (sourceQueryFamilyLift q t s l) :=
  (sourceQueryFamilyLift_lipschitz q hq t s l).choose_spec.continuous.measurable

theorem sourceQueryDerivativeLift_measurable
    (hdq : ∀ t s, ∃ A, LipschitzWith A (dq t s))
    (t : ℕ) (s : S) (l : Option (GaussianStackIndex Unit t)) :
    Measurable (sourceQueryDerivativeLift dq t s l) :=
  (sourceQueryDerivativeLift_lipschitz dq hdq t s l).choose_spec.continuous.measurable

end Lift
end AmpLean
