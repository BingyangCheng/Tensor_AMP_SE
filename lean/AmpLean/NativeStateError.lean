import AmpLean.NativeAMPStepBounds

/-! A normalized comparison of complete native states. Keeping the saved
field and covariance is essential for the next empirical Jacobian. -/

namespace AmpLean

theorem normalizedFrobenius_zero {I P : Type*} [Fintype I] [Fintype P] :
    normalizedFrobenius (0 : I → P → ℝ) = 0 := by
  have h : matrixEuclidean (0 : I → P → ℝ) = 0 := by ext ip; rfl
  simp only [normalizedFrobenius, h, norm_zero, mul_zero]

theorem normalizedFrobenius_sub_triangle {I P : Type*} [Fintype I] [Fintype P]
    (X Y Z : I → P → ℝ) :
    normalizedFrobenius (X-Z) ≤ normalizedFrobenius (X-Y) + normalizedFrobenius (Y-Z) := by
  have h : X-Z = (X-Y)+(Y-Z) := by abel
  rw [h]
  exact normalizedFrobenius_triangle _ _

section State
variable {S : Type*} {I P : S → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (P n)]

def NativeAMPStateError (z w : NativeAMPState I P) (δ : ℝ) : Prop :=
  ∀ n, normalizedFrobenius (z.previous n-w.previous n) ≤ δ ∧
    normalizedFrobenius (z.current n-w.current n) ≤ δ ∧
    normalizedFrobenius (z.previousField n-w.previousField n) ≤ δ ∧
    ‖(z.previousCovariance n).val-(w.previousCovariance n).val‖ ≤ δ

theorem NativeAMPStateError.refl (z : NativeAMPState I P) :
    NativeAMPStateError z z 0 := by
  intro n
  simp only [sub_self, normalizedFrobenius_zero, norm_zero, le_refl, and_self]

theorem NativeAMPStateError.mono {z w : NativeAMPState I P} {δ ε : ℝ}
    (h : NativeAMPStateError z w δ) (hδε : δ ≤ ε) : NativeAMPStateError z w ε :=
  fun n => ⟨(h n).1.trans hδε, (h n).2.1.trans hδε,
    (h n).2.2.1.trans hδε, (h n).2.2.2.trans hδε⟩

theorem NativeAMPStateError.triangle {x y z : NativeAMPState I P} {δ ε : ℝ}
    (hxy : NativeAMPStateError x y δ) (hyz : NativeAMPStateError y z ε) :
    NativeAMPStateError x z (δ+ε) := by
  intro n
  refine ⟨(normalizedFrobenius_sub_triangle _ _ _).trans
    (add_le_add (hxy n).1 (hyz n).1), ?_, ?_, ?_⟩
  · exact (normalizedFrobenius_sub_triangle _ _ _).trans
      (add_le_add (hxy n).2.1 (hyz n).2.1)
  · exact (normalizedFrobenius_sub_triangle _ _ _).trans
      (add_le_add (hxy n).2.2.1 (hyz n).2.2.1)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hxy n).2.2.2 (hyz n).2.2.2)

end State
end AmpLean

