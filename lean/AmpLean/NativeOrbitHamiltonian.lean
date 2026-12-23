import AmpLean.NativeGaussianEmbedding

/-! The sparse multi-species Hamiltonian is exactly the original
rectangular tensor form. The factorial comes from the actual orbit sum,
not from an assumed agreement of normalization conventions. -/

namespace AmpLean

theorem finite_sum_supported_injective {A D : Type*} [Fintype A] [Fintype D]
    (e : A → D) (he : Function.Injective e) (f : D → ℝ)
    (hf : ∀ d, d ∉ Set.range e → f d = 0) :
    (∑ d, f d) = ∑ a, f (e a) := by
  classical
  calc
    _ = ∑ d : D, if d ∈ Set.range e then f d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : d ∈ Set.range e <;> simp [h,hf d]
    _ = ∑ d ∈ Finset.univ.filter (fun d => d ∈ Set.range e), f d := by
      rw [Finset.sum_filter]
    _ = ∑ a : A, f (e a) := by
      symm
      apply Finset.sum_bij (fun a _ => e a)
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,rfl⟩⟩
      · intro a ha b hb hab
        exact he hab
      · intro d hd
        obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hd).2
        exact ⟨a,Finset.mem_univ _,ha⟩
      · intro a ha
        rfl

section NativeOrbitHamiltonian
variable {M : Type*} (I : M → Type*) [Fintype M] [DecidableEq M]
    [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]

noncomputable def nativeDistinctModeInteraction (g : ℝ) (τ : M → M) : ℝ :=
  if Function.Bijective τ then g else 0

theorem nativeDistinctModeInteraction_nonneg (g : ℝ) (hg : 0 ≤ g) (τ : M → M) :
    0 ≤ nativeDistinctModeInteraction g τ := by
  classical
  unfold nativeDistinctModeInteraction
  split_ifs <;> positivity

noncomputable def nativeSparseHamiltonian (g : ℝ)
    (G : (M → ((m : M) × I m)) → ℝ) (x : ((m : M) × I m) → ℝ) : ℝ :=
  ∑ w : M → ((m : M) × I m), nativeDistinctModeInteraction g (fun m => (w m).1) *
    G w * ∏ m, x (w m)

omit [∀ m, DecidableEq (I m)] in
theorem nativeSparseHamiltonian_orbit_sum (g : ℝ)
    (G : (M → ((m : M) × I m)) → ℝ) (x : ((m : M) × I m) → ℝ) :
    nativeSparseHamiltonian I g G x =
      ∑ i : (m : M) → I m, ∑ σ : Equiv.Perm M,
        g * G (nativePermutationIndex I (i,σ)) * ∏ m, x ⟨m,i m⟩ := by
  classical
  rw [nativeSparseHamiltonian, finite_sum_supported_injective (nativePermutationIndex I)
    (nativePermutationIndex_injective I)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro σ hσ
    have hp : (∏ m, x (nativePermutationIndex I (i,σ) m)) = ∏ m, x ⟨m,i m⟩ :=
      Equiv.prod_comp σ (fun m => x ⟨m,i m⟩)
    rw [hp]
    simp only [nativePermutationIndex, nativeDistinctModeInteraction]
    rw [if_pos σ.bijective]
  · intro w hw
    have hb : ¬Function.Bijective (fun m => (w m).1) := by
      intro h
      exact hw ((nativePermutationIndex_range I w).mpr h)
    simp only [nativeDistinctModeInteraction, if_neg hb, zero_mul]

theorem nativeSparseHamiltonian_rectangular (g : ℝ)
    (G : (M → ((m : M) × I m)) → ℝ) (x : ((m : M) × I m) → ℝ) :
    nativeSparseHamiltonian I g G x =
      (g * Real.sqrt (Nat.factorial (Fintype.card M) : ℝ)) *
        ∑ i : (m : M) → I m, nativeOrbitGaussian I G i * ∏ m, x ⟨m,i m⟩ := by
  have hc : 0 < (Nat.factorial (Fintype.card M) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hs : Real.sqrt (Nat.factorial (Fintype.card M) : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [nativeSparseHamiltonian_orbit_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nativeOrbitGaussian_apply]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  field_simp
  ring

end NativeOrbitHamiltonian
end AmpLean
