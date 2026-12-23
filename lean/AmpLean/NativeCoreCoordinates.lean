import AmpLean.NativeFiniteCalculus
import AmpLean.CoreReactionStability

/-! Connecting a single full heterogeneous core to every output-mode
slice. The complementary modes are actual subtypes of the full mode set,
and the full latent tensor is identified with its slice contraction. -/

namespace AmpLean
set_option maxHeartbeats 2200000

section Coordinates
variable {S : Type*} {P I : S → Type*}
    [Fintype S] [DecidableEq S] [∀ s, Fintype (P s)] [∀ s, Fintype (I s)]

noncomputable def nativeModeCore (C : ((s : S) → P s) → ℝ) (n : S)
    (a : P n) (p : (m : {m : S // m ≠ n}) → P m) : ℝ :=
  C ((Equiv.piSplitAt n P).symm (a,p))

noncomputable def nativeModeCovarianceMap (C : ((s : S) → P s) → ℝ)
    (α : S → ℝ) (n : S)
    (E : (s : S) → EuclideanSpace ℝ (P s × P s)) : EuclideanSpace ℝ (P n × P n) :=
  coreCovarianceMap (nativeModeCore C n) (α n) (fun m : {m : S // m ≠ n} => E m)

noncomputable def nativeModeReactionMap (C : ((s : S) → P s) → ℝ)
    (α : S → ℝ) (n : S)
    (Q J : (s : S) → EuclideanSpace ℝ (P s × P s)) : EuclideanSpace ℝ (P n × P n) :=
  coreReactionMap (nativeModeCore C n) (α n)
    (fun m : {m : S // m ≠ n} => Q m) (fun m : {m : S // m ≠ n} => J m)

noncomputable def nativeFullTensor (C : ((s : S) → P s) → ℝ)
    (A : (s : S) → I s → P s → ℝ) (i : (s : S) → I s) : ℝ :=
  ∑ p, C p * ∏ s, A s (i s) (p s)

omit [∀ s, Fintype (P s)] [∀ s, Fintype (I s)] in
theorem nativeMode_product_split (f : S → ℝ) (n : S) :
    (∏ s, f s) = f n * ∏ m : {m : S // m ≠ n}, f m := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ n)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase n) (by simp) f

omit [∀ s, Fintype (I s)] in
theorem nativeFullTensor_mode_slice (C : ((s : S) → P s) → ℝ)
    (A : (s : S) → I s → P s → ℝ) (i : (s : S) → I s) (n : S) :
    nativeFullTensor C A i =
      nativeLatentTensor (nativeModeCore C n) (A n)
        (fun m : {m : S // m ≠ n} => A m) (i n) (fun m => i m) := by
  unfold nativeFullTensor nativeLatentTensor
  rw [← Equiv.sum_comp (Equiv.piSplitAt n P).symm
    (fun p => C p * ∏ s, A s (i s) (p s)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro p hp
  rw [nativeMode_product_split _ n]
  have he : (Equiv.piSplitAt n P).symm (a,p) n = a := by simp [Equiv.piSplitAt]
  have ho (m : {m : S // m ≠ n}) : (Equiv.piSplitAt n P).symm (a,p) m = p m := by
    simp [Equiv.piSplitAt, m.property]
  simp only [he, ho, nativeModeCore]
  ring

theorem nativeFullTensor_signal_factorization [∀ s, Nonempty (I s)]
    (C : ((s : S) → P s) → ℝ) (ν : ℝ)
    (A X : (s : S) → I s → P s → ℝ) (n : S) (i₀ : I n) (b : P n) :
    ν⁻¹ * (∑ i : (m : {m : S // m ≠ n}) → I m,
      nativeFullTensor C A ((Equiv.piSplitAt n I).symm (i₀,i)) *
        nativeCoreFeature (nativeModeCore C n) (fun m : {m : S // m ≠ n} => X m) i b) =
      ∑ a, A n i₀ a * nativeModeCovarianceMap C
        (fun k => (∏ m : {m : S // m ≠ k}, (Fintype.card (I m) : ℝ))/ν) n
        (fun m => nativeOverlap (A m) (X m)) (a,b) := by
  have he (i : (m : {m : S // m ≠ n}) → I m) :
      nativeFullTensor C A ((Equiv.piSplitAt n I).symm (i₀,i)) =
      nativeLatentTensor (nativeModeCore C n) (A n)
        (fun m : {m : S // m ≠ n} => A m) i₀ i := by
    rw [nativeFullTensor_mode_slice C A _ n]
    have hi : (Equiv.piSplitAt n I).symm (i₀,i) n = i₀ := by simp [Equiv.piSplitAt]
    have hj : (fun m : {m : S // m ≠ n} => (Equiv.piSplitAt n I).symm (i₀,i) m) = i := by
      funext m
      simp [Equiv.piSplitAt, m.property]
    rw [hi,hj]
  simp_rw [he]
  exact nativeSignal_factorization (nativeModeCore C n) ν (A n)
    (fun m : {m : S // m ≠ n} => A m) (fun m => X m) i₀ b

theorem nativeModeCovarianceMap_posSemidef
    (C : ((s : S) → P s) → ℝ) (α : S → ℝ) (n : S) (hα : 0 ≤ α n)
    (X : (s : S) → I s → P s → ℝ) :
    Matrix.PosSemidef (fun a b => nativeModeCovarianceMap C α n
      (fun m => nativeOverlap (X m) (X m)) (a,b)) :=
  coreCovarianceMap_overlap_posSemidef (nativeModeCore C n) (α n) hα
    (fun m : {m : S // m ≠ n} => X m)

theorem nativeModeCovarianceMap_norm_bound
    (C : ((s : S) → P s) → ℝ) (α : S → ℝ) (n : S)
    (X Y : (s : S) → I s → P s → ℝ) :
    ‖nativeModeCovarianceMap C α n (fun m => nativeOverlap (X m) (Y m))‖ ≤
      |α n| * ‖coreCovarianceMap (nativeModeCore C n) 1‖ *
        ∏ m : {m : S // m ≠ n}, normalizedFrobenius (X m)*normalizedFrobenius (Y m) := by
  apply (coreCovarianceMap_growth (nativeModeCore C n) (α n) _).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun m _ => nativeOverlap_norm_bound (X m) (Y m))

end Coordinates
end AmpLean
