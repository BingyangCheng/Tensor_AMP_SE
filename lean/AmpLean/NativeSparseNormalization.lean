import AmpLean.NativeSparseCovariance
import AmpLean.NativeEmbeddingScale

/-! Species weights in the actual sparse covariance gradient and Hessian.
The finite source scale gives exactly product(I_m)/nu for each output
mode. No limiting species proportions enter this finite identity. -/

namespace AmpLean
section SparseNormalization
variable {p : ℕ}

theorem nativeSparseCovariance_weighted_gradient (g : ℝ)
    (lam q : Fin p → ℝ) (n : Fin p) :
    speciesCovarianceGradient (nativeDistinctModeInteraction g) (fun m => lam m * q m) n =
      ((Nat.factorial p : ℝ)*g^2 * ∏ m ∈ Finset.univ.erase n, lam m) *
        ∏ m ∈ Finset.univ.erase n, q m := by
  rw [nativeSparseCovariance_gradient,Finset.prod_mul_distrib]
  ring

theorem nativeSparseCovariance_weighted_hessian (g : ℝ)
    (lam q : Fin p → ℝ) (n m : Fin p) :
    lam m * speciesCovarianceHessian (nativeDistinctModeInteraction g)
        (fun k => lam k * q k) n m =
      if n = m then 0 else
        ((Nat.factorial p : ℝ)*g^2 * ∏ k ∈ Finset.univ.erase n, lam k) *
          ∏ k ∈ (Finset.univ.erase n).erase m, q k := by
  classical
  rw [nativeSparseCovariance_hessian]
  by_cases hnm : n = m
  · simp only [hnm,ite_true,mul_zero]
  · simp only [hnm,ite_false]
    rw [Finset.prod_mul_distrib]
    have hp := Finset.mul_prod_erase (Finset.univ.erase n) lam
      (Finset.mem_erase.mpr ⟨Ne.symm hnm,Finset.mem_univ m⟩)
    rw [← hp]
    ring

theorem nativeSourceInteractionScale_sq (p : ℕ) (L ν : ℝ)
    (hL : 0 ≤ L) (hν : 0 ≤ ν) :
    (nativeSourceInteractionScale p L ν)^2 = L^(p-1)/((Nat.factorial p : ℝ)*ν) := by
  unfold nativeSourceInteractionScale
  rw [Real.sq_sqrt (by positivity)]

theorem nativeSparse_finite_normalization
    (sizes : Fin p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hsizes : ∀ m, 0 < sizes m) (n : Fin p) :
    (Nat.factorial p : ℝ)*
      (nativeSourceInteractionScale p (∑ m, sizes m) ν)^2 *
        (∏ m ∈ Finset.univ.erase n, sizes m/(∑ k, sizes k)) =
      (∏ m ∈ Finset.univ.erase n, sizes m)/ν := by
  classical
  have hL : 0 < ∑ m, sizes m := Finset.sum_pos'
    (fun m _ => le_of_lt (hsizes m)) ⟨n,Finset.mem_univ _,hsizes n⟩
  have hfac : (Nat.factorial p : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [nativeSourceInteractionScale_sq p _ ν hL.le hν.le,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ n),
    Finset.card_univ,Fintype.card_fin]
  field_simp
  ring

end SparseNormalization
end AmpLean
