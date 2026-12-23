import AmpLean.NativeCoreCoordinates
import AmpLean.NativeCoreAnswerReadout

/-! Literal primitive scalar reactions and their core-weighted block matrix.
Previous channels index the matrix row, current channels the column.
Mixed-time overlaps and Jacobians may be nonsymmetric. -/

namespace AmpLean
set_option maxHeartbeats 2600000
attribute [local irreducible] nativeModeReactionMap coreReactionMap coreCovarianceMap

section Reaction
variable {M : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    (C : ((m : M) → P m) → ℝ) (α : M → ℝ)
    (Q J : (m : M) → EuclideanSpace ℝ (P m × P m))

noncomputable def nativePrimitiveReaction (n : M)
    (r q : (m : M) → P m) : ℝ :=
  α n * ∑ m : {m : M // m ≠ n},
    C q * J m (q m,r m) *
      ∏ k ∈ Finset.univ.erase m, Q k (q k,r k)

omit [∀ m, DecidableEq (P m)] in
theorem nativePrimitiveReaction_core_weighted (n : M) (a b : P n) :
    (∑ r : (m : {m : M // m ≠ n}) → P m,
      ∑ q : (m : {m : M // m ≠ n}) → P m,
        C ((Equiv.piSplitAt n P).symm (b,r)) *
          nativePrimitiveReaction C α Q J n
            ((Equiv.piSplitAt n P).symm (b,r))
            ((Equiv.piSplitAt n P).symm (a,q))) =
      nativeModeReactionMap C α n Q J (a,b) := by
  classical
  rw [nativeModeReactionMap,coreReactionMap_apply]
  have ho (c : P n) (z : (m : {m : M // m ≠ n}) → P m)
      (m : {m : M // m ≠ n}) :
      (Equiv.piSplitAt n P).symm (c,z) m = z m := by
    simp [Equiv.piSplitAt,m.property]
  simp_rw [nativePrimitiveReaction,Finset.mul_sum]
  conv_lhs =>
    enter [2,r]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  simp only [nativeModeCore]
  rw [ho a q m,ho b r m]
  have hp :
      (∏ k ∈ Finset.univ.erase m,
        Q k ((Equiv.piSplitAt n P).symm (a,q) k,(Equiv.piSplitAt n P).symm (b,r) k)) =
      ∏ k ∈ Finset.univ.erase m, Q k (q k,r k) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [ho a q k,ho b r k]
  rw [hp]
  ring

theorem nativePrimitiveReaction_core_action (n : M)
    (x : EuclideanSpace ℝ (P n)) :
    nativeCoreAnswerReadout C n id
        (fun r => ∑ q : (m : M) → P m, x (q n) * nativePrimitiveReaction C α Q J n r q) =
      nativeMatrixOperator (nativeModeReactionMap C α n Q J) x := by
  classical
  ext b
  rw [nativeCoreAnswerReadout_complement,nativeMatrixOperator_apply]
  have hn (a : P n) (q : (m : {m : M // m ≠ n}) → P m) :
      (Equiv.piSplitAt n P).symm (a,q) n = a := by simp [Equiv.piSplitAt]
  simp_rw [← Equiv.sum_comp (Equiv.piSplitAt n P).symm
    (fun q => x (q n) * nativePrimitiveReaction C α Q J n _ q)]
  simp only [Fintype.sum_prod_type,hn,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← nativePrimitiveReaction_core_weighted C α Q J n a b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [id_eq]
  rw [hn]
  ring

theorem nativePrimitiveReaction_corrected_block (n : M)
    (h : ((m : M) → P m) → ℝ) (x : EuclideanSpace ℝ (P n)) :
    nativeCoreAnswerReadout C n id
        (fun r => h r - ∑ q : (m : M) → P m,
          x (q n) * nativePrimitiveReaction C α Q J n r q) =
      nativeCoreAnswerReadout C n id h -
        nativeMatrixOperator (nativeModeReactionMap C α n Q J) x := by
  rw [show (fun r => h r - ∑ q : (m : M) → P m,
      x (q n)*nativePrimitiveReaction C α Q J n r q) =
    h - (fun r => ∑ q : (m : M) → P m,
      x (q n)*nativePrimitiveReaction C α Q J n r q) from rfl,
    map_sub,nativePrimitiveReaction_core_action]

end Reaction
end AmpLean
