import AmpLean.NativePopulationReadouts

/-! The signed-core vector field is a concrete linear readout of primitive
tuple answers. An injected answer coordinate has exactly one core weight;
coordinates outside the designated block have zero derivative. -/

namespace AmpLean
set_option maxHeartbeats 1800000
section Readout
variable {M R : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)]
    [∀ m, DecidableEq (P m)] [Fintype R]

noncomputable def nativeCoreAnswerReadout
    (C : ((m : M) → P m) → ℝ) (n : M) (ι : ((m : M) → P m) → R) :
    (R → ℝ) →L[ℝ] EuclideanSpace ℝ (P n) :=
  ∑ r, (ContinuousLinearMap.proj (ι r)).smulRight (EuclideanSpace.single (r n) (C r))

omit [Fintype R] in
theorem nativeCoreAnswerReadout_apply
    (C : ((m : M) → P m) → ℝ) (n : M) (ι : ((m : M) → P m) → R)
    (w : R → ℝ) (a : P n) :
    nativeCoreAnswerReadout C n ι w a =
      ∑ r, w (ι r) * if r n = a then C r else 0 := by
  change (EuclideanSpace.proj a) (nativeCoreAnswerReadout C n ι w) = _
  simp [nativeCoreAnswerReadout,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,map_sum,EuclideanSpace.single_apply,eq_comm]

omit [Fintype R] in
theorem nativeCoreAnswerReadout_basis [DecidableEq R]
    (C : ((m : M) → P m) → ℝ) (n : M) (ι : ((m : M) → P m) → R)
    (hι : Function.Injective ι) (q : (m : M) → P m) :
    nativeCoreAnswerReadout C n ι (Pi.single (ι q) 1) =
      EuclideanSpace.single (q n) (C q) := by
  classical
  simp [nativeCoreAnswerReadout,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,Pi.single_apply,hι.eq_iff,eq_comm]

omit [Fintype R] in
theorem nativeCoreAnswerReadout_unused [DecidableEq R]
    (C : ((m : M) → P m) → ℝ) (n : M) (ι : ((m : M) → P m) → R)
    (k : R) (hk : ∀ q, ι q ≠ k) :
    nativeCoreAnswerReadout C n ι (Pi.single k 1) = 0 := by
  classical
  simp [nativeCoreAnswerReadout,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,Pi.single_apply,hk]

omit [Fintype R] in
theorem nativeCoreAnswerReadout_complement
    (C : ((m : M) → P m) → ℝ) (n : M) (ι : ((m : M) → P m) → R)
    (w : R → ℝ) (a : P n) :
    nativeCoreAnswerReadout C n ι w a =
      ∑ r : (m : {m : M // m ≠ n}) → P m,
        C ((Equiv.piSplitAt n P).symm (a,r)) *
          w (ι ((Equiv.piSplitAt n P).symm (a,r))) := by
  classical
  rw [nativeCoreAnswerReadout_apply,
    ← Equiv.sum_comp (Equiv.piSplitAt n P).symm
      (fun r => w (ι r) * if r n = a then C r else 0),
    Fintype.sum_prod_type]
  simp [Equiv.piSplitAt,Finset.mul_sum,mul_comm]

noncomputable def nativeSerializedField
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (ι : ((m : M) → P m) → R) :
    EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R) →L[ℝ] EuclideanSpace ℝ (P n) :=
  (nativeMatrixOperator Θ).comp
      (nativeCoordinateProjection (B := (P n ⊕ P n) ⊕ R)
        (fun a : P n => Sum.inl (Sum.inl a))) +
    (nativeCoreAnswerReadout C n ι).comp
      (ContinuousLinearMap.pi (fun k => EuclideanSpace.proj (Sum.inr k)))

theorem nativeSerializedField_row
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (ι : ((m : M) → P m) → R)
    (e : (P n ⊕ P n) → ℝ) (w : R → ℝ) :
    nativeSerializedField C n Θ ι (euclideanHistoryEquiv (P n ⊕ P n) R (e,w)) =
      nativeMatrixOperator Θ
        ((WithLp.equiv 2 (P n → ℝ)).symm (fun a => e (Sum.inl a))) +
      nativeCoreAnswerReadout C n ι w := by
  rfl

end Readout
end AmpLean
