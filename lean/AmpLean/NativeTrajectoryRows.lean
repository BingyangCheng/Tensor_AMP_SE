import AmpLean.NativeStateRows
import AmpLean.NativeInitialization

/-! A complete native trajectory row contains the planted row, iterates
X^0 through X^T, and fields B^0 through B^(T-1). Its Euclidean energy
retains all these coordinates, rather than only one-time marginals. -/

namespace AmpLean
set_option maxHeartbeats 2400000

abbrev NativeTrajectoryIndex (P : Type*) (T : ℕ) :=
  P ⊕ ((Fin (T+1) × P) ⊕ (Fin T × P))

noncomputable def nativeTrajectoryArray {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)] (A : NativeArrays I P)
    (z : ℕ → NativeAMPState I P) (n : S) (T : ℕ) :
    I n → NativeTrajectoryIndex (P n) T → ℝ :=
  fun i => Sum.elim (A n i) (Sum.elim
    (fun tp => (z tp.1.val).current n i tp.2)
    (fun tp => (z (tp.1.val+1)).previousField n i tp.2))

noncomputable def nativeTrajectoryRow {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)] (A : NativeArrays I P)
    (z : ℕ → NativeAMPState I P) (n : S) (T : ℕ) (i : I n) :
    EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T) :=
  nativeRow (nativeTrajectoryArray A z n T) i

theorem nativeTrajectoryRow_difference_energy {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (P n)] (A : NativeArrays I P)
    (z w : ℕ → NativeAMPState I P) (n : S) (T : ℕ) (i : I n) :
    ‖nativeTrajectoryRow A z n T i-nativeTrajectoryRow A w n T i‖^2 =
      (∑ t : Fin (T+1), ‖nativeRow ((z t.val).current n-(w t.val).current n) i‖^2) +
      ∑ t : Fin T, ‖nativeRow ((z (t.val+1)).previousField n-
        (w (t.val+1)).previousField n) i‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_prod_type,
    nativeTrajectoryRow, nativeTrajectoryArray, nativeRow, WithLp.equiv_symm_pi_apply,
    PiLp.sub_apply, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, sub_self,
    norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add]

theorem nativeTrajectory_average_difference_energy {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] (A : NativeArrays I P)
    (z w : ℕ → NativeAMPState I P) (n : S) (T : ℕ) :
    finiteRowAverage (fun i =>
      ‖nativeTrajectoryRow A z n T i-nativeTrajectoryRow A w n T i‖^2) =
      (∑ t : Fin (T+1), (normalizedFrobenius ((z t.val).current n-(w t.val).current n))^2) +
      ∑ t : Fin T, (normalizedFrobenius ((z (t.val+1)).previousField n-
        (w (t.val+1)).previousField n))^2 := by
  simp only [nativeTrajectoryRow_difference_energy, normalizedFrobenius_row_energy,
    finiteRowAverage, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_comm

theorem nativeTrajectory_average_difference_bound {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)] (A : NativeArrays I P)
    (z w : ℕ → NativeAMPState I P) (n : S) (T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ∀ t ≤ T, NativeAMPStateError (z t) (w t) δ) :
    finiteRowAverage (fun i =>
      ‖nativeTrajectoryRow A z n T i-nativeTrajectoryRow A w n T i‖^2) ≤
      (2*(T : ℝ)+1)*δ^2 := by
  rw [nativeTrajectory_average_difference_energy]
  have hX : ∀ t : Fin (T+1),
      (normalizedFrobenius ((z t.val).current n-(w t.val).current n))^2 ≤ δ^2 := by
    intro t
    exact (sq_le_sq₀ (normalizedFrobenius_nonneg _) hδ).mpr
      ((herr t.val (by omega) n).2.1)
  have hB : ∀ t : Fin T,
      (normalizedFrobenius ((z (t.val+1)).previousField n-
        (w (t.val+1)).previousField n))^2 ≤ δ^2 := by
    intro t
    exact (sq_le_sq₀ (normalizedFrobenius_nonneg _) hδ).mpr
      ((herr (t.val+1) (by omega) n).2.2.1)
  calc
    _ ≤ (∑ _ : Fin (T+1), δ^2) + ∑ _ : Fin T, δ^2 :=
      add_le_add (Finset.sum_le_sum (fun t _ => hX t))
        (Finset.sum_le_sum (fun t _ => hB t))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end AmpLean
