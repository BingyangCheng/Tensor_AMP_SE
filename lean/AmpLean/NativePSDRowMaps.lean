import AmpLean.NativeRowDerivative
import AmpLean.CoreFeatureFactorization

/-! Covariance-dependent row maps on the PSD cone. The field derivative is
the genuine Frechet derivative; no values outside the covariance domain
are required. Bounds are local on covariance balls. -/

namespace AmpLean
set_option maxHeartbeats 1800000
open scoped Topology

abbrev NativeCovariance (P : Type*) [Fintype P] :=
  {S : EuclideanSpace ℝ (P × P) // Matrix.PosSemidef (fun a b => S (a,b))}

noncomputable def nativeFieldJacobian {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (b : EuclideanSpace ℝ P) (S : NativeCovariance P) : EuclideanSpace ℝ (P × P) :=
  nativeDerivativeMatrix (fderiv ℝ (fun z => f z S) b)

theorem nativeFieldJacobian_row_action {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (b v : EuclideanSpace ℝ P) (S : NativeCovariance P) (a : P) :
    (fderiv ℝ (fun z => f z S) b v) a =
      ∑ k, v k * nativeFieldJacobian f b S (k,a) :=
  nativeDerivativeMatrix_row_action _ _ _

theorem nativeFieldJacobian_hasFDerivAt {P : Type*} [Fintype P] [DecidableEq P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (b : EuclideanSpace ℝ P) (S : NativeCovariance P)
    (hf : DifferentiableAt ℝ (fun z => f z S) b) :
    HasFDerivAt (fun z => f z S) (fderiv ℝ (fun z => f z S) b) b :=
  hf.hasFDerivAt

structure NativeRowMapBounds {P : Type*} [Fintype P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (R L : ℝ) : Prop where
  constant_nonneg : 0 ≤ L
  field_differentiable : ∀ b S, DifferentiableAt ℝ (fun z => f z S) b
  zero_bound : ∀ S, ‖S.val‖ ≤ R → ‖f 0 S‖ ≤ L
  row_bound : ∀ b c S T, ‖S.val‖ ≤ R → ‖T.val‖ ≤ R →
    ‖f b S-f c T‖ ≤ L*‖b-c‖ + L*(1+‖c‖)*‖S.val-T.val‖
  derivative_bound : ∀ b S, ‖S.val‖ ≤ R → ‖fderiv ℝ (fun z => f z S) b‖ ≤ L
  derivative_difference : ∀ b c S T, ‖S.val‖ ≤ R → ‖T.val‖ ≤ R →
    ‖fderiv ℝ (fun z => f z S) b-fderiv ℝ (fun z => f z T) c‖ ≤
      L*(‖b-c‖+‖S.val-T.val‖)

def NativeRowMapRegular {P : Type*} [Fintype P]
    (f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P) : Prop :=
  ∀ R ≥ 0, ∃ L, NativeRowMapBounds f R L

theorem NativeRowMapBounds.field_bound {P : Type*} [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (b c : EuclideanSpace ℝ P) (S : NativeCovariance P) (hS : ‖S.val‖ ≤ R) :
    ‖f b S-f c S‖ ≤ L*‖b-c‖ := by
  simpa using h.row_bound b c S S hS hS

theorem NativeRowMapBounds.growth {P : Type*} [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (b : EuclideanSpace ℝ P) (S : NativeCovariance P) (hS : ‖S.val‖ ≤ R) :
    ‖f b S‖ ≤ L*(1+‖b‖) := by
  have hr := h.field_bound b 0 S hS
  have hz := h.zero_bound S hS
  have ht := norm_add_le (f b S-f 0 S) (f 0 S)
  simp only [sub_add_cancel, sub_zero] at *
  linarith

theorem NativeRowMapBounds.jacobian_bound {P : Type*} [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (b : EuclideanSpace ℝ P) (S : NativeCovariance P) (hS : ‖S.val‖ ≤ R) :
    ‖nativeFieldJacobian f b S‖ ≤ Real.sqrt (Fintype.card P : ℝ)*L :=
  (nativeDerivativeMatrix_norm_bound _).trans
    (mul_le_mul_of_nonneg_left (h.derivative_bound b S hS) (Real.sqrt_nonneg _))

theorem NativeRowMapBounds.jacobian_difference {P : Type*} [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    {R L : ℝ} (h : NativeRowMapBounds f R L)
    (b c : EuclideanSpace ℝ P) (S T : NativeCovariance P)
    (hS : ‖S.val‖ ≤ R) (hT : ‖T.val‖ ≤ R) :
    ‖nativeFieldJacobian f b S-nativeFieldJacobian f c T‖ ≤
      (Real.sqrt (Fintype.card P : ℝ)*L)*(‖b-c‖+‖S.val-T.val‖) := by
  change ‖nativeDerivativeMatrix _-nativeDerivativeMatrix _‖ ≤ _
  apply (nativeDerivativeMatrix_difference_bound _ _).trans
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left (h.derivative_difference b c S T hS hT)
      (Real.sqrt_nonneg (Fintype.card P : ℝ)))


theorem NativeRowMapRegular.continuous {P : Type*} [Fintype P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    (h : NativeRowMapRegular f) :
    Continuous (fun z : EuclideanSpace ℝ P × NativeCovariance P => f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L,hL⟩ := h (‖x.2.val‖+1) (by positivity)
  apply continuousAt_of_locally_lipschitz zero_lt_one (L*(2+‖x.1‖))
  intro y hy
  have hb : ‖y.1-x.1‖ ≤ dist y x := by
    simpa only [dist_eq_norm] using (show dist y.1 x.1 ≤ dist y x from le_max_left _ _)
  have hS : ‖y.2.val-x.2.val‖ ≤ dist y x := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      (show dist y.2 x.2 ≤ dist y x from le_max_right _ _)
  have hyS : ‖y.2.val‖ ≤ ‖x.2.val‖+1 := by
    have hn := norm_le_norm_add_norm_sub' y.2.val x.2.val
    linarith
  rw [dist_eq_norm]
  have hr := hL.row_bound y.1 x.1 y.2 x.2 hyS (by linarith)
  calc
    _ ≤ L*‖y.1-x.1‖ + L*(1+‖x.1‖)*‖y.2.val-x.2.val‖ := hr
    _ ≤ L*dist y x + L*(1+‖x.1‖)*dist y x :=
      add_le_add (mul_le_mul_of_nonneg_left hb hL.constant_nonneg)
        (mul_le_mul_of_nonneg_left hS (mul_nonneg hL.constant_nonneg (by positivity)))
    _ = _ := by ring

theorem NativeRowMapRegular.continuous_jacobian {P : Type*} [Fintype P] [DecidableEq P]
    {f : EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P}
    (h : NativeRowMapRegular f) :
    Continuous (fun z : EuclideanSpace ℝ P × NativeCovariance P =>
      nativeFieldJacobian f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L,hL⟩ := h (‖x.2.val‖+1) (by positivity)
  apply continuousAt_of_locally_lipschitz zero_lt_one (2*Real.sqrt (Fintype.card P : ℝ)*L)
  intro y hy
  have hb : ‖y.1-x.1‖ ≤ dist y x := by
    simpa only [dist_eq_norm] using (show dist y.1 x.1 ≤ dist y x from le_max_left _ _)
  have hS : ‖y.2.val-x.2.val‖ ≤ dist y x := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      (show dist y.2 x.2 ≤ dist y x from le_max_right _ _)
  have hyS : ‖y.2.val‖ ≤ ‖x.2.val‖+1 := by
    have hn := norm_le_norm_add_norm_sub' y.2.val x.2.val
    linarith
  rw [dist_eq_norm]
  have hr := hL.jacobian_difference y.1 x.1 y.2 x.2 hyS (by linarith)
  calc
    _ ≤ (Real.sqrt (Fintype.card P : ℝ)*L)*
        (‖y.1-x.1‖+‖y.2.val-x.2.val‖) := hr
    _ ≤ (Real.sqrt (Fintype.card P : ℝ)*L)*(dist y x+dist y x) :=
      mul_le_mul_of_nonneg_left (add_le_add hb hS)
        (mul_nonneg (Real.sqrt_nonneg _) hL.constant_nonneg)
    _ = _ := by ring

end AmpLean
