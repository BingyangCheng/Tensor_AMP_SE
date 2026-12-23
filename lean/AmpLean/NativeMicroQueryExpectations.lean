import AmpLean.NativeSourceQueryRegularity

/-! Actual Gaussian expectations of the serialized history derivative.
The core factor is obtained from the derivative identity and linearity
of the integral; it is not an assumed population-Jacobian match. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2200000

section Moment
variable {M R : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    [Fintype R]

noncomputable def nativeSerializedJacobianMoment
    (C : ((n : M) → P n) → ℝ) (n : M)
    (Θ : EuclideanSpace ℝ (P n × P n)) (K : NativeCovariance (P n))
    (f : EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (ι : ((n : M) → P n) → R)
    (ρ : Measure (EuclideanSpace ℝ ((P n ⊕ P n) ⊕ R))) :
    EuclideanSpace ℝ (P n × P n) :=
  matrixEuclidean (fun a b => ∫ x,
    nativeFieldJacobian f (nativeSerializedField C n Θ ι x) K (a,b) ∂ρ)

end Moment

section Micro
variable {M : Type} {D : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    [Fintype D] {L : ℕ}
    (ord : ((n : M) → P n) ≃ Fin L) (hL : 0 < L)
    (C : ((n : M) → P n) → ℝ)
    (Θ : ℕ → (n : M) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : M) → NativeCovariance (P n))
    (f : (n : M) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H u : ℕ)
    (η : (n : M) → Measure ((P n ⊕ P n) → ℝ))
    (A : (n : M) → Matrix (GaussianStackIndex Unit u) D ℝ)

theorem nativeSourceQueryDerivative_previous
    (hu : u < H*L) (hp : 0 < u/L) (n : M) (q : (m : M) → P m) :
    sourceGaussianQueryDerivative η A
        (nativeSourceQueryDerivatives ord hL C Θ K f H u) n none
          (nativePriorBlockIndex ord hL u hp q) =
      C q * nativeSerializedJacobianMoment C n (Θ (u/L-1) n) (K (u/L-1) n)
        (f n (u/L-1)) (nativePriorBlockIndex ord hL u hp)
        (euclideanGaussianRowLaw (η n) (A n)) (q n,nativeMicroChannel ord hL u n) := by
  unfold sourceGaussianQueryDerivative
  simp_rw [nativeSourceQueryDerivatives_new,
    nativeNewMicroQueryDerivative_basis ord hL C Θ K f H u hu hp]
  rw [integral_const_mul]
  rfl

theorem nativeSourceQueryDerivative_other_blocks
    (hu : u < H*L) (hp : 0 < u/L) (n : M)
    (r : GaussianStackIndex Unit u) (hr : sourceStackClock u r/L ≠ u/L-1) :
    sourceGaussianQueryDerivative η A
      (nativeSourceQueryDerivatives ord hL C Θ K f H u) n none r = 0 := by
  unfold sourceGaussianQueryDerivative
  simp_rw [nativeSourceQueryDerivatives_new,
    nativeNewMicroQueryDerivative_other_blocks ord hL C Θ K f H u hu hp n _ r hr]
  simp only [integral_zero]

theorem nativeSourceQueryDerivative_initial (hzero : u/L = 0) (n : M)
    (r : GaussianStackIndex Unit u) :
    sourceGaussianQueryDerivative η A
      (nativeSourceQueryDerivatives ord hL C Θ K f H u) n none r = 0 := by
  unfold sourceGaussianQueryDerivative
  simp_rw [nativeSourceQueryDerivatives_new]
  simp [nativeNewMicroQueryDerivative,hzero]

theorem nativeSourceQueryDerivative_after_horizon (hu : H*L ≤ u) (n : M)
    (r : GaussianStackIndex Unit u) :
    sourceGaussianQueryDerivative η A
      (nativeSourceQueryDerivatives ord hL C Θ K f H u) n none r = 0 := by
  unfold sourceGaussianQueryDerivative
  simp_rw [nativeSourceQueryDerivatives_new]
  simp [nativeNewMicroQueryDerivative,not_lt.mpr hu]

end Micro
end AmpLean
