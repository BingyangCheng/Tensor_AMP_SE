import AmpLean.NativePopulationReadouts
import AmpLean.GaussianPrefixMoments

/-! Old native row readouts commute with Gaussian-history restriction.
Only previously assigned coefficient entries are used by these readouts. -/

namespace AmpLean
set_option maxHeartbeats 1800000

noncomputable def nativePopulationRestrict {P : Type*} [Fintype P] (t : ℕ) :
    EuclideanSpace ℝ (NativePopulationIndex P (t+1)) →
      EuclideanSpace ℝ (NativePopulationIndex P t) :=
  euclideanHistoryRestrict (P ⊕ P) (Fin t × P) (Fin (t+1) × P)
    (fun sp => (sp.1.castSucc,sp.2))

theorem nativePopulationRestrict_static {P : Type*} [Fintype P] (t : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P (t+1))) (p : P ⊕ P) :
    nativePopulationRestrict t x (Sum.inl p) = x (Sum.inl p) := rfl

theorem nativePopulationRestrict_field {P : Type*} [Fintype P] (t : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P (t+1))) (s : Fin t) (p : P) :
    nativePopulationRestrict t x (Sum.inr (s,p)) = x (Sum.inr (s.castSucc,p)) := rfl

theorem nativePopulationPlanted_prefix {P : Type*} [Fintype P] (t : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P (t+1))) :
    nativePopulationPlanted (t+1) x = nativePopulationPlanted t (nativePopulationRestrict t x) := by
  ext p
  rfl

theorem nativePopulationField_prefix {P : Type*} [Fintype P]
    (Θ Θ' : ℕ → EuclideanSpace ℝ (P × P)) (t : ℕ)
    (hΘ : ∀ r < t, Θ' r = Θ r) (s : Fin t)
    (x : EuclideanSpace ℝ (NativePopulationIndex P (t+1))) :
    nativePopulationField Θ' (t+1) s.castSucc x =
      nativePopulationField Θ t s (nativePopulationRestrict t x) := by
  ext p
  rw [nativePopulationField_apply,nativePopulationField_apply]
  simp only [Fin.coe_castSucc,hΘ s.val s.isLt]
  rfl

theorem nativePopulationIterate_prefix {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ Θ' : ℕ → EuclideanSpace ℝ (P × P)) (K K' : ℕ → NativeCovariance P)
    (t : ℕ) (hΘ : ∀ r < t, Θ' r = Θ r) (hK : ∀ r < t, K' r = K r)
    (s : Fin (t+1)) (x : EuclideanSpace ℝ (NativePopulationIndex P (t+1))) :
    nativePopulationIterate f Θ' K' (t+1) s.castSucc x =
      nativePopulationIterate f Θ K t s (nativePopulationRestrict t x) := by
  by_cases hs : s.val = 0
  · change (if h : s.val = 0 then _ else _) = (if h : s.val = 0 then _ else _)
    rw [dif_pos hs,dif_pos hs]
    ext p
    rfl
  · let r : Fin t := ⟨s.val-1,by omega⟩
    change (if h : s.val = 0 then _ else _) = (if h : s.val = 0 then _ else _)
    rw [dif_neg hs,dif_neg hs]
    change f r.val (nativePopulationField Θ' (t+1) r.castSucc x) (K' r.val) =
      f r.val (nativePopulationField Θ t r (nativePopulationRestrict t x)) (K r.val)
    rw [nativePopulationField_prefix Θ Θ' t hΘ r x,hK r.val r.isLt]

end AmpLean
