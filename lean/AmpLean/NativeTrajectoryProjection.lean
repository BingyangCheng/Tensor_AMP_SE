import AmpLean.NativeTrajectoryRows
import AmpLean.RowLawProjection
import AmpLean.LipschitzRowTransport

/-! The state rows needed for empirical coefficient limits are explicit
linear projections of the complete trajectory. Zero-time saved rows are
zero, and the previous iterate is taken from the preceding time. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 600000

noncomputable def nativeTrajectoryStateProjection {P : Type*} [Fintype P] (T t : ℕ) :
    EuclideanSpace ℝ (NativeTrajectoryIndex P T) →L[ℝ] EuclideanSpace ℝ (Fin 4 × P) :=
  if ht : t ≤ T then
    LinearMap.toContinuousLinearMap
      { toFun := fun x => (WithLp.equiv 2 ((Fin 4 × P) → ℝ)).symm (fun rp =>
          if rp.1 = 0 then x (Sum.inl rp.2)
          else if rp.1 = 1 then
            if h0 : t = 0 then 0 else
              x (Sum.inr (Sum.inl (⟨t-1, by omega⟩, rp.2)))
          else if rp.1 = 2 then x (Sum.inr (Sum.inl (⟨t, by omega⟩, rp.2)))
          else if h0 : t = 0 then 0 else
            x (Sum.inr (Sum.inr (⟨t-1, by omega⟩, rp.2))))
        map_add' := by
          intro x y
          ext rp
          dsimp only [WithLp.equiv_symm_pi_apply, PiLp.add_apply]
          split_ifs <;> simp
        map_smul' := by
          intro a x
          ext rp
          dsimp only [WithLp.equiv_symm_pi_apply, PiLp.smul_apply]
          split_ifs <;> simp }
  else 0

theorem nativeTrajectoryStateProjection_apply {P : Type*} [Fintype P]
    (T t : ℕ) (ht : t ≤ T) (x : EuclideanSpace ℝ (NativeTrajectoryIndex P T))
    (r : Fin 4) (p : P) :
    nativeTrajectoryStateProjection T t x (r,p) =
      if r = 0 then x (Sum.inl p)
      else if r = 1 then
        if t = 0 then 0 else x (Sum.inr (Sum.inl (⟨t-1, by omega⟩, p)))
      else if r = 2 then x (Sum.inr (Sum.inl (⟨t, by omega⟩, p)))
      else if h0 : t = 0 then 0 else x (Sum.inr (Sum.inr (⟨t-1, by omega⟩, p))) := by
  simp only [nativeTrajectoryStateProjection, dif_pos ht]
  rfl

attribute [local irreducible] nativeTrajectoryStateProjection

def NativePathHistoryConsistent {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)] (z : ℕ → NativeAMPState I P) : Prop :=
  (z 0).previous = 0 ∧ (z 0).previousField = 0 ∧
    ∀ t, (z (t+1)).previous = (z t).current

theorem nativeOraclePath_history_consistent {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (Θ Ω : ℕ → (n : S) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : S) → NativeCovariance (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) :
    NativePathHistoryConsistent (nativeOraclePath f Θ Ω K A X₀ H) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem nativeTrajectoryStateProjection_row {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)] (A : NativeArrays I P) (z : ℕ → NativeAMPState I P)
    (hz : NativePathHistoryConsistent z) (n : S) (T t : ℕ) (ht : t ≤ T) (i : I n) :
    nativeTrajectoryStateProjection T t (nativeTrajectoryRow A z n T i) =
      nativeStateRow A (z t) n i := by
  ext ⟨r,p⟩
  rw [nativeTrajectoryStateProjection_apply T t ht]
  cases t with
  | zero =>
      fin_cases r <;>
        simp [nativeTrajectoryRow, nativeTrajectoryArray, nativeRow,
          nativeStateRow, nativeStateArray, matrixEuclidean, hz.1, hz.2.1]
  | succ t =>
      fin_cases r <;>
        simp [nativeTrajectoryRow, nativeTrajectoryArray, nativeRow,
          nativeStateRow, nativeStateArray, matrixEuclidean, hz.2.2 t]

noncomputable def nativeTrajectoryStateLaw {P : Type*} [Fintype P] {T : ℕ}
    (ρ : SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex P T))) (t : ℕ) :
    SecondMomentLaw (EuclideanSpace ℝ (Fin 4 × P)) :=
  let A : EuclideanSpace ℝ (NativeTrajectoryIndex P T) →L[ℝ]
      EuclideanSpace ℝ (Fin 4 × P) := nativeTrajectoryStateProjection T t
  ρ.mapLipschitz A ‖A‖₊ A.lipschitz

theorem nativeState_row_limit_of_trajectory
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k n, Fintype (I k n)]
    [∀ n, Fintype (P n)]
    (μ : (k : ℕ) → Measure (Sample k))
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z : (k : ℕ) → Sample k → ℕ → NativeAMPState (I k) P)
    (hz : ∀ k ω, NativePathHistoryConsistent (z k ω)) (n : S) (T t : ℕ) (ht : t ≤ T)
    (ρ : SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)))
    (hrow : PseudoLipschitzTwoRowLimit μ
      (fun k ω => nativeTrajectoryRow (A k ω) (z k ω) n T) ρ.measure) :
    PseudoLipschitzTwoRowLimit μ
      (fun k ω i => nativeStateRow (A k ω) (z k ω t) n i) (nativeTrajectoryStateLaw ρ t).measure := by
  have h := pseudoLipschitzTwoRowLimit_continuousLinearMap μ _ ρ.measure hrow
    (nativeTrajectoryStateProjection T t)
  simpa only [nativeTrajectoryStateProjection_row _ _ (hz _ _) _ _ _ ht,
    nativeTrajectoryStateLaw, SecondMomentLaw.mapLipschitz] using h

end AmpLean
