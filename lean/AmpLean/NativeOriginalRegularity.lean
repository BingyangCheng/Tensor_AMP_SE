import AmpLean.NativePSDRowMaps
import AmpLean.NativeMatrixOperator

/-! The quantitative assumptions of Appendix B use spectral covariance
balls and Frobenius Jacobian norms. They imply the PSD-domain interfaces
used for native row-array estimates, with no additional regularity
outside the PSD cone and no nonsingularity assumption. -/

namespace AmpLean

structure NativeSpectralRowMapBounds {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (R L : ℝ) : Prop where
  constant_nonneg : 0 ≤ L
  field_differentiable : ∀ b S, DifferentiableAt ℝ (fun z => f z S) b
  zero_bound : ∀ S, ‖nativeMatrixOperator S.val‖ ≤ R → ‖f 0 S‖ ≤ L
  row_bound : ∀ b c S T,
    ‖nativeMatrixOperator S.val‖ ≤ R → ‖nativeMatrixOperator T.val‖ ≤ R →
    ‖f b S-f c T‖ ≤ L*‖b-c‖ + L*(1+‖c‖)*‖S.val-T.val‖
  jacobian_bound : ∀ b S, ‖nativeMatrixOperator S.val‖ ≤ R →
    ‖nativeFieldJacobian f b S‖ ≤ L
  jacobian_difference : ∀ b c S T,
    ‖nativeMatrixOperator S.val‖ ≤ R → ‖nativeMatrixOperator T.val‖ ≤ R →
    ‖nativeFieldJacobian f b S-nativeFieldJacobian f c T‖ ≤
      L*(‖b-c‖+‖S.val-T.val‖)

def NativeSpectralRowMapRegular {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P) : Prop :=
  ∀ R ≥ 0, ∃ L, NativeSpectralRowMapBounds f R L

theorem NativeSpectralRowMapBounds.to_frobenius {P : Type*}
    [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeSpectralRowMapBounds f R L) :
    NativeRowMapBounds f R L where
  constant_nonneg := h.constant_nonneg
  field_differentiable := h.field_differentiable
  zero_bound := fun S hS => h.zero_bound S
    ((nativeMatrixOperator_norm_bound S.val).trans hS)
  row_bound := fun b c S T hS hT => h.row_bound b c S T
    ((nativeMatrixOperator_norm_bound S.val).trans hS)
    ((nativeMatrixOperator_norm_bound T.val).trans hT)
  derivative_bound := fun b S hS =>
    (nativeDerivativeMatrix_operator_le _).trans
      (h.jacobian_bound b S ((nativeMatrixOperator_norm_bound S.val).trans hS))
  derivative_difference := fun b c S T hS hT =>
    (nativeDerivativeMatrix_operator_difference _ _).trans
      (h.jacobian_difference b c S T
        ((nativeMatrixOperator_norm_bound S.val).trans hS)
        ((nativeMatrixOperator_norm_bound T.val).trans hT))

theorem NativeSpectralRowMapRegular.to_frobenius {P : Type*}
    [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    (h : NativeSpectralRowMapRegular f) : NativeRowMapRegular f := by
  intro R hR
  obtain ⟨L,hL⟩ := h R hR
  exact ⟨L,hL.to_frobenius⟩

theorem NativeSpectralRowMapRegular.continuous {P : Type*}
    [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    (h : NativeSpectralRowMapRegular f) :
    Continuous (fun z : EuclideanSpace ℝ P × NativeCovariance P => f z.1 z.2) :=
  h.to_frobenius.continuous

theorem NativeSpectralRowMapRegular.continuous_jacobian {P : Type*}
    [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    (h : NativeSpectralRowMapRegular f) :
    Continuous (fun z : EuclideanSpace ℝ P × NativeCovariance P =>
      nativeFieldJacobian f z.1 z.2) :=
  h.to_frobenius.continuous_jacobian

end AmpLean

