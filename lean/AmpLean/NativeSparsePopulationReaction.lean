import AmpLean.NativePrimitiveReaction
import AmpLean.NativeSparseNormalization

/-! The actual sparse Hessian produces the primitive scalar reaction.
This algebraic interface makes its query-overlap and expected-derivative
inputs explicit; their Gaussian identification is supplied separately. -/

namespace AmpLean
set_option maxHeartbeats 2200000

theorem nativeComplement_erase_product {M : Type*} [Fintype M] [DecidableEq M]
    (w : M → ℝ) (n : M) (m : {m : M // m ≠ n}) :
    (∏ k ∈ Finset.univ.erase m, w k) =
      ∏ k ∈ (Finset.univ.erase n).erase m.val, w k := by
  classical
  apply Finset.prod_bij (fun k _ => k.val)
  · intro k hk
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨k.property,Finset.mem_univ _⟩⟩
    intro he
    exact (Finset.mem_erase.mp hk).1 (Subtype.ext he)
  · intro k _ l _ he
    exact Subtype.ext he
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hkm,hk⟩
    refine ⟨⟨k,(Finset.mem_erase.mp hk).1⟩,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
    intro he
    exact hkm (congrArg Subtype.val he)
  · intro k _
    rfl

noncomputable def nativeSparseReactionScale {p : ℕ} (g : ℝ) (lam : Fin p → ℝ) :
    Fin p → ℝ :=
  fun n => (Nat.factorial p : ℝ)*g^2*∏ k ∈ Finset.univ.erase n, lam k

theorem nativeSparseReactionScale_finite {p : ℕ}
    (sizes : Fin p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hsizes : ∀ m, 0 < sizes m) (n : Fin p) :
    nativeSparseReactionScale
        (nativeSourceInteractionScale p (∑ m, sizes m) ν)
        (fun m => sizes m/(∑ k, sizes k)) n =
      (∏ m ∈ Finset.univ.erase n, sizes m)/ν :=
  nativeSparse_finite_normalization sizes ν hν hsizes n

theorem nativeSparseReactionScale_original {p : ℕ}
    (c : Fin p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hc : ∀ m, 0 < c m) (hprod : ∏ m, c m = 1) (n : Fin p) :
    nativeSparseReactionScale
        (nativeSourceInteractionScale p (∑ m, c m) ν)
        (fun m => c m/(∑ k, c k)) n = 1/(ν*c n) := by
  have hp := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ n)
  rw [hprod] at hp
  have he : (∏ m ∈ Finset.univ.erase n, c m) = 1/c n :=
    (eq_div_iff (ne_of_gt (hc n))).mpr (by simpa only [mul_comm] using hp)
  rw [nativeSparseReactionScale_finite c ν hν hc n,he]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]

section Entry
variable {p : ℕ} {P : Fin p → Type*} {R : Type*}
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    [Fintype R] [DecidableEq R]
    (C : ((m : Fin p) → P m) → ℝ) (g : ℝ) (lam : Fin p → ℝ)
    (Q J : (m : Fin p) → EuclideanSpace ℝ (P m × P m))
    (Qsrc : Option R → Option R → Fin p → ℝ)
    (jsrc : Fin p → Option R → R → ℝ)

omit [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)] [Fintype R] [DecidableEq R] in
theorem nativeSparseSourceReaction_entry
    (r q : (m : Fin p) → P m) (k : R) (n : Fin p)
    (hQ : ∀ m, Qsrc none (some k) m = lam m * Q m (q m,r m))
    (hj : ∀ m, jsrc m none k = C q * J m (q m,r m)) :
    sourcePopulationReaction (nativeDistinctModeInteraction g) lam Qsrc jsrc none k n =
      nativePrimitiveReaction C (nativeSparseReactionScale g lam) Q J n r q := by
  classical
  have hQfun : Qsrc none (some k) = fun m => lam m * Q m (q m,r m) := funext hQ
  rw [sourcePopulationReaction,hQfun]
  simp_rw [hj,nativeSparseCovariance_weighted_hessian]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ n)]
  simp only [ite_true,zero_mul,add_zero]
  rw [Finset.sum_subtype (p := fun m : Fin p => m ≠ n) (Finset.univ.erase n) (by simp) _]
  simp only [nativePrimitiveReaction,nativeSparseReactionScale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [if_neg (Ne.symm m.property),
    ← nativeComplement_erase_product (fun k => Q k (q k,r k)) n m]
  ring

end Entry
end AmpLean
