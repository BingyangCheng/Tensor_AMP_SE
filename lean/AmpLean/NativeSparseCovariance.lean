import AmpLean.NativeOrbitHamiltonian

/-! The concrete sparse distinct-mode source interaction has polynomial
p! g^2 product(q_m). Its actual coordinate derivatives match the
rectangular scalar covariance and reaction kernels. -/

namespace AmpLean
set_option maxHeartbeats 2000000

section SparseCovariance
variable {p : ℕ}

theorem nativeSparseCovariance_polynomial (g : ℝ) (q : Fin p → ℝ) :
    speciesCovariancePolynomial (nativeDistinctModeInteraction g) q =
      (Nat.factorial p : ℝ) * g^2 * ∏ m, q m := by
  classical
  let e : Equiv.Perm (Fin p) → (Fin p → Fin p) := fun σ => σ
  have he : Function.Injective e := by intro σ τ h; exact Equiv.ext (congrFun h)
  have hr (τ : Fin p → Fin p) : τ ∈ Set.range e ↔ Function.Bijective τ := by
    constructor
    · rintro ⟨σ,rfl⟩; exact σ.bijective
    · intro h; exact ⟨Equiv.ofBijective τ h,rfl⟩
  rw [speciesCovariancePolynomial,finite_sum_supported_injective e he]
  · have hterm (σ : Equiv.Perm (Fin p)) :
        (nativeDistinctModeInteraction g (e σ))^2 * ∏ m, q (e σ m) = g^2 * ∏ m, q m := by
      simp only [e,nativeDistinctModeInteraction,if_pos σ.bijective]
      rw [Equiv.prod_comp]
    simp_rw [hterm]
    simp [Fintype.card_perm,mul_assoc]
  · intro τ hτ
    have hb : ¬Function.Bijective τ := fun h => hτ ((hr τ).mpr h)
    simp only [nativeDistinctModeInteraction,if_neg hb,zero_pow (by decide : 2 ≠ 0),zero_mul]

theorem nativeProduct_coordinate_derivative (q : Fin p → ℝ) (n : Fin p) :
    HasDerivAt (fun t : ℝ => ∏ m, (q m + t * (if m = n then 1 else 0)))
      (∏ m ∈ Finset.univ.erase n, q m) 0 := by
  classical
  have h := HasDerivAt.finset_prod (u := Finset.univ) (fun m (_ : m ∈ Finset.univ) =>
    ((hasDerivAt_id (0 : ℝ)).mul_const (if m = n then 1 else 0)).const_add (q m))
  simpa [id_eq,mul_ite] using h

theorem nativeSparseCovariance_gradient (g : ℝ) (q : Fin p → ℝ) (n : Fin p) :
    speciesCovarianceGradient (nativeDistinctModeInteraction g) q n =
      (Nat.factorial p : ℝ) * g^2 * ∏ m ∈ Finset.univ.erase n, q m := by
  have hs := speciesCovariancePolynomial_derivative (nativeDistinctModeInteraction g) q n
  have hr := (nativeProduct_coordinate_derivative q n).const_mul
    ((Nat.factorial p : ℝ)*g^2)
  have hfun : (fun t : ℝ => speciesCovariancePolynomial (nativeDistinctModeInteraction g)
      (fun m => q m + t * (if m = n then 1 else 0))) =
      (fun t : ℝ => (Nat.factorial p : ℝ)*g^2 *
        ∏ m, (q m + t * (if m = n then 1 else 0))) := by
    funext t
    exact nativeSparseCovariance_polynomial g _
  rw [hfun] at hs
  exact hs.unique hr

theorem nativeSparseCovariance_hessian (g : ℝ) (q : Fin p → ℝ) (n m : Fin p) :
    speciesCovarianceHessian (nativeDistinctModeInteraction g) q n m =
      if n = m then 0 else
        (Nat.factorial p : ℝ) * g^2 * ∏ k ∈ (Finset.univ.erase n).erase m, q k := by
  classical
  have hs := speciesCovarianceGradient_derivative (nativeDistinctModeInteraction g) q n m
  have hd := HasDerivAt.finset_prod (u := Finset.univ.erase n)
    (fun k (_ : k ∈ Finset.univ.erase n) =>
      ((hasDerivAt_id (0 : ℝ)).mul_const (if k = m then 1 else 0)).const_add (q k))
  have hr : HasDerivAt
      (fun t : ℝ => (Nat.factorial p : ℝ)*g^2 *
        ∏ k ∈ Finset.univ.erase n, (q k + t * (if k = m then 1 else 0)))
      ((Nat.factorial p : ℝ)*g^2 *
        (if n = m then 0 else ∏ a ∈ (Finset.univ.erase n).erase m, q a)) 0 := by
    simpa [id_eq,zero_mul,add_zero,one_mul,smul_eq_mul,mul_ite,eq_comm] using
      hd.const_mul ((Nat.factorial p : ℝ)*g^2)
  have hfun : (fun t : ℝ => speciesCovarianceGradient (nativeDistinctModeInteraction g)
      (fun k => q k + t * (if k = m then 1 else 0)) n) =
      (fun t : ℝ => (Nat.factorial p : ℝ)*g^2 *
        ∏ k ∈ Finset.univ.erase n, (q k + t * (if k = m then 1 else 0))) := by
    funext t
    exact nativeSparseCovariance_gradient g _ n
  rw [hfun] at hs
  simpa only [mul_ite,mul_zero] using hs.unique hr

end SparseCovariance
end AmpLean
