import AmpLean.NativeOrbitHamiltonian
import AmpLean.NativeCoreCoordinates

/-! The actual ordered source Hamiltonian gradient equals the scalar
rectangular contraction. Differentiating the proved Hamiltonian identity
keeps both the factorial and the source ambient normalization exact. -/

namespace AmpLean
set_option maxHeartbeats 1800000

section RectangularDerivative
variable {M : Type*} (I : M → Type*) [Fintype M] [DecidableEq M]
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]

noncomputable def nativeRectangularScalarField (G : ((m : M) → I m) → ℝ)
    (x : ((m : M) × I m) → ℝ) (n : M) (i₀ : I n) : ℝ :=
  ∑ i : (m : {m : M // m ≠ n}) → I m,
    G ((Equiv.piSplitAt n I).symm (i₀,i)) * ∏ m : {m : M // m ≠ n}, x ⟨m.1,i m⟩

theorem nativeRectangularHamiltonian_coordinate_derivative
    (G : ((m : M) → I m) → ℝ) (x : ((m : M) × I m) → ℝ) (n : M) (i₀ : I n) :
    HasDerivAt
      (fun t : ℝ => ∑ i : (m : M) → I m, G i *
        ∏ m, (x ⟨m,i m⟩ + t * (if (⟨m,i m⟩ : (m : M) × I m) = ⟨n,i₀⟩ then 1 else 0)))
      (nativeRectangularScalarField I G x n i₀) 0 := by
  classical
  let H : ℝ → ℝ := fun t => ∑ j : I n,
    ∑ i : (m : {m : M // m ≠ n}) → I m,
      G ((Equiv.piSplitAt n I).symm (j,i)) *
        ((x ⟨n,j⟩ + t * (if j = i₀ then 1 else 0)) *
          ∏ m : {m : M // m ≠ n}, x ⟨m.1,i m⟩)
  have hfun : (fun t : ℝ => ∑ i : (m : M) → I m, G i *
        ∏ m, (x ⟨m,i m⟩ + t * (if (⟨m,i m⟩ : (m : M) × I m) = ⟨n,i₀⟩ then 1 else 0))) = H := by
    funext t
    rw [← Equiv.sum_comp (Equiv.piSplitAt n I).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [nativeMode_product_split _ n]
    have hn : (Equiv.piSplitAt n I).symm (j,i) n = j := by simp [Equiv.piSplitAt]
    have ho (m : {m : M // m ≠ n}) :
        (Equiv.piSplitAt n I).symm (j,i) m = i m := by
      simp [Equiv.piSplitAt,m.property]
    have hδ (m : {m : M // m ≠ n}) :
        (⟨m.1,i m⟩ : (m : M) × I m) ≠ ⟨n,i₀⟩ := by
      intro h
      exact m.property (congrArg Sigma.fst h)
    simp only [hn,ho]
    have hself : (⟨n,j⟩ : (m : M) × I m) = ⟨n,i₀⟩ ↔ j = i₀ :=
      sigma_mk_injective.eq_iff
    simp only [hself,if_neg (hδ _),mul_zero,add_zero]
  rw [hfun]
  have hd : HasDerivAt H
      (∑ j : I n, ∑ i : (m : {m : M // m ≠ n}) → I m,
        G ((Equiv.piSplitAt n I).symm (j,i)) *
          ((if j = i₀ then 1 else 0) * ∏ m : {m : M // m ≠ n}, x ⟨m.1,i m⟩)) 0 := by
    apply HasDerivAt.sum
    intro j hj
    apply HasDerivAt.sum
    intro i hi
    simpa only [id_eq,one_mul] using ((((hasDerivAt_id (0 : ℝ)).mul_const (if j = i₀ then 1 else 0)).const_add
      (x ⟨n,j⟩)).mul_const (∏ m : {m : M // m ≠ n}, x ⟨m.1,i m⟩)).const_mul
        (G ((Equiv.piSplitAt n I).symm (j,i)))
  convert hd using 1
  simp [nativeRectangularScalarField, mul_ite, ite_mul]

end RectangularDerivative

section SourceField
variable {p : ℕ} (I : Fin p → Type*)
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]

theorem nativeEmbeddedSourceField_exact
    (g : ℝ) (G : (Fin p → ((m : Fin p) × I m)) → ℝ)
    (x : ((m : Fin p) × I m) → ℝ) (n : Fin p) (i₀ : I n) :
    ((finiteSourceResponseMatrix (fun i (_ : Unit) => x i)
      (fun w => nativeDistinctModeInteraction g (fun m => (w m).1))).mulVec G
        ((),⟨n,i₀⟩)) =
      (((Real.sqrt (Fintype.card ((m : Fin p) × I m) : ℝ))^(p-1))⁻¹ *
        (g * Real.sqrt (Nat.factorial p : ℝ))) *
          nativeRectangularScalarField I (nativeOrbitGaussian I G) x n i₀ := by
  have hs := finiteSourceResponse_coordinate_derivative
    (fun i (_ : Unit) => x i)
    (fun w => nativeDistinctModeInteraction g (fun m => (w m).1)) G () ⟨n,i₀⟩
  have hr := ((nativeRectangularHamiltonian_coordinate_derivative I
    (nativeOrbitGaussian I G) x n i₀).const_mul
      (g * Real.sqrt (Nat.factorial p : ℝ))).const_mul
        (((Real.sqrt (Fintype.card ((m : Fin p) × I m) : ℝ))^(p-1))⁻¹)
  have hfun : (fun t : ℝ => ((Real.sqrt (Fintype.card ((m : Fin p) × I m) : ℝ))^(p-1))⁻¹ *
      ∑ w, nativeDistinctModeInteraction g (fun m => (w m).1) * G w *
        ∏ k, (x (w k) + t * (if w k = ⟨n,i₀⟩ then 1 else 0))) =
      (fun t : ℝ => ((Real.sqrt (Fintype.card ((m : Fin p) × I m) : ℝ))^(p-1))⁻¹ *
        ((g * Real.sqrt (Nat.factorial p : ℝ)) *
          ∑ i : (m : Fin p) → I m, nativeOrbitGaussian I G i *
            ∏ m, (x ⟨m,i m⟩ + t * (if (⟨m,i m⟩ : (m : Fin p) × I m) = ⟨n,i₀⟩ then 1 else 0)))) := by
    funext t
    congr 1
    simpa only [nativeSparseHamiltonian,Fintype.card_fin] using
      nativeSparseHamiltonian_rectangular I g G
        (fun j => x j + t * (if j = ⟨n,i₀⟩ then 1 else 0))
  rw [hfun] at hs
  simpa only [mul_assoc] using hs.unique hr

end SourceField
end AmpLean
