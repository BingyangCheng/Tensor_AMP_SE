import AmpLean.NativeCoreAnswerReadout
import AmpLean.NativeJacobianRowLimit

/-! Genuine history derivatives of the scalar channel queries. The core
readout and fixed PSD covariance enter the actual denoiser; its Frechet
derivative produces C_p J[p_m,r_m] in the manuscript's row convention. -/

open MeasureTheory
open scoped NNReal
namespace AmpLean
set_option maxHeartbeats 2400000
section Queries
variable {M R : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)]
    [∀ m, DecidableEq (P m)] [Fintype R]

noncomputable def nativeSerializedQuery
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((m : M) → P m) → R) (a : P n)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R)) : ℝ :=
  f (nativeSerializedField C n Θ ι x) K a

noncomputable def nativeSerializedQueryDerivative
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((m : M) → P m) → R) (a : P n)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R)) : (R → ℝ) →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp
    ((fderiv ℝ (fun b => f b K) (nativeSerializedField C n Θ ι x)).comp
      (nativeCoreAnswerReadout C n ι))

theorem nativeSerializedQuery_hasFDerivAt
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : NativeRowMapRegular f) (ι : ((m : M) → P m) → R) (a : P n)
    (e : (P n ⊕ P n) → ℝ) (w : R → ℝ) :
    HasFDerivAt
      (fun v => nativeSerializedQuery C n Θ K f ι a
        (euclideanHistoryEquiv (P n ⊕ P n) R (e,v)))
      (nativeSerializedQueryDerivative C n Θ K f ι a
        (euclideanHistoryEquiv (P n ⊕ P n) R (e,w))) w := by
  obtain ⟨L,hL⟩ := hf ‖K.val‖ (norm_nonneg _)
  let b := nativeMatrixOperator Θ
    ((WithLp.equiv 2 (P n → ℝ)).symm (fun a => e (Sum.inl a)))
  have hconst : HasFDerivAt (fun _ : R → ℝ => b)
      (0 : (R → ℝ) →L[ℝ] EuclideanSpace ℝ (P n)) w := hasFDerivAt_const b w
  have hfield : HasFDerivAt (fun v => b+nativeCoreAnswerReadout C n ι v)
      (nativeCoreAnswerReadout C n ι) w := by
    simpa only [zero_add] using
      hconst.add (nativeCoreAnswerReadout C n ι).hasFDerivAt
  have h := (hL.field_differentiable (b+nativeCoreAnswerReadout C n ι w) K).hasFDerivAt.comp w hfield
  have hh := (EuclideanSpace.proj a).hasFDerivAt.comp w h
  simpa only [nativeSerializedQuery,nativeSerializedQueryDerivative,nativeSerializedField_row,
    b,ContinuousLinearMap.comp_assoc] using hh

theorem nativeSerializedQueryDerivative_expansion
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((m : M) → P m) → R) (a : P n)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R)) :
    nativeSerializedQueryDerivative C n Θ K f ι a x =
      ∑ q, (C q * nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K (q n,a)) •
        (ContinuousLinearMap.proj (ι q)) := by
  classical
  ext w
  simp only [nativeSerializedQueryDerivative,ContinuousLinearMap.comp_apply,
    nativeCoreAnswerReadout,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,map_sum,map_smul,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hs : EuclideanSpace.single (q n) (C q) =
      C q • EuclideanSpace.single (q n) (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single_apply]
  rw [hs,map_smul]
  change w (ι q)*(C q*nativeFieldJacobian f _ K (q n,a)) = _
  ring

theorem nativeSerializedQueryDerivative_basis [DecidableEq R]
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((m : M) → P m) → R) (hι : Function.Injective ι) (a : P n)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R)) (q : (m : M) → P m) :
    nativeSerializedQueryDerivative C n Θ K f ι a x (Pi.single (ι q) 1) =
      C q * nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K (q n,a) := by
  rw [nativeSerializedQueryDerivative_expansion]
  simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,Pi.single_apply,hι.eq_iff,eq_comm]

theorem nativeSerializedQueryDerivative_unused [DecidableEq R]
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((m : M) → P m) → R) (a : P n)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R)) (k : R) (hk : ∀ q, ι q ≠ k) :
    nativeSerializedQueryDerivative C n Θ K f ι a x (Pi.single k 1) = 0 := by
  simp only [nativeSerializedQueryDerivative,ContinuousLinearMap.comp_apply,
    nativeCoreAnswerReadout_unused C n ι k hk,map_zero]

theorem nativeSerializedQuery_lipschitz
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : NativeRowMapRegular f) (ι : ((m : M) → P m) → R) (a : P n) :
    ∃ L, LipschitzWith L (nativeSerializedQuery C n Θ K f ι a) := by
  obtain ⟨L,hL⟩ := nativeRowMap_fixed_lipschitz f hf K
  refine ⟨L*‖nativeSerializedField C n Θ ι‖₊,?_⟩
  simpa only [one_mul,nativeSerializedQuery,Function.comp_def] using
    (euclidean_coordinate_lipschitz a).comp (hL.comp (nativeSerializedField C n Θ ι).lipschitz)

theorem nativeSerializedQueryDerivative_continuous
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : NativeRowMapRegular f) (ι : ((m : M) → P m) → R) (a : P n) :
    Continuous (nativeSerializedQueryDerivative C n Θ K f ι a) := by
  classical
  have he : nativeSerializedQueryDerivative C n Θ K f ι a = fun x =>
      ∑ q, (C q * nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K (q n,a)) •
        (ContinuousLinearMap.proj (ι q)) :=
    funext (nativeSerializedQueryDerivative_expansion C n Θ K f ι a)
  rw [he]
  apply continuous_finset_sum
  intro q hq
  have hj : Continuous (fun x => nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K) :=
    hf.continuous_jacobian.comp
    ((nativeSerializedField C n Θ ι).continuous.prodMk continuous_const)
  exact (continuous_const.mul ((EuclideanSpace.proj (q n,a)).continuous.comp hj)).smul continuous_const

theorem nativeSerializedQueryDerivative_bound
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : NativeRowMapRegular f) (ι : ((m : M) → P m) → R) (a : P n) :
    ∃ B : ℝ≥0, ∀ x, ‖nativeSerializedQueryDerivative C n Θ K f ι a x‖₊ ≤ B := by
  obtain ⟨L,hL⟩ := hf ‖K.val‖ (norm_nonneg _)
  let A : EuclideanSpace ℝ (P n) →L[ℝ] ℝ := EuclideanSpace.proj a
  let B : ℝ≥0 := ‖A‖₊ * ⟨L,hL.constant_nonneg⟩ *
    ‖nativeCoreAnswerReadout C n ι‖₊
  refine ⟨B,fun x => ?_⟩
  have hb := A.opNorm_comp_le
    ((fderiv ℝ (fun b => f b K) (nativeSerializedField C n Θ ι x)).comp
      (nativeCoreAnswerReadout C n ι))
  have hc := (fderiv ℝ (fun b => f b K) (nativeSerializedField C n Θ ι x)).opNorm_comp_le
    (nativeCoreAnswerReadout C n ι)
  have ht := hL.derivative_bound (nativeSerializedField C n Θ ι x) K le_rfl
  change ‖nativeSerializedQueryDerivative C n Θ K f ι a x‖ ≤ (B : ℝ)
  have he := hb.trans (mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg A))
  simpa only [B,NNReal.coe_mul,coe_nnnorm,mul_assoc] using he

noncomputable def nativeSerializedJacobianReadout
    (C : ((m : M) → P m) → ℝ) (n : M)
    (ι : ((m : M) → P m) → R) (a : P n) :
    EuclideanSpace ℝ (P n × P n) →L[ℝ] ((R → ℝ) →L[ℝ] ℝ) :=
  ∑ q, (EuclideanSpace.proj (q n,a)).smulRight (C q • ContinuousLinearMap.proj (ι q))

theorem nativeSerializedQueryDerivative_readout
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((m : M) → P m) → R) (a : P n)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R)) :
    nativeSerializedQueryDerivative C n Θ K f ι a x =
      nativeSerializedJacobianReadout C n ι a
        (nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K) := by
  rw [nativeSerializedQueryDerivative_expansion]
  simp only [nativeSerializedJacobianReadout,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,smul_smul,mul_comm]
  rfl

theorem nativeSerializedQueryDerivative_lipschitz
    (C : ((m : M) → P m) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (hf : NativeRowMapRegular f) (ι : ((m : M) → P m) → R) (a : P n) :
    ∃ B, LipschitzWith B (nativeSerializedQueryDerivative C n Θ K f ι a) := by
  obtain ⟨L,hL⟩ := nativeFieldJacobian_fixed_lipschitz f hf K
  have he : nativeSerializedQueryDerivative C n Θ K f ι a = fun x =>
      nativeSerializedJacobianReadout C n ι a
        (nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K) :=
    funext (nativeSerializedQueryDerivative_readout C n Θ K f ι a)
  rw [he]
  exact ⟨_,(nativeSerializedJacobianReadout C n ι a).lipschitz.comp
    (hL.comp (nativeSerializedField C n Θ ι).lipschitz)⟩

end Queries
end AmpLean
