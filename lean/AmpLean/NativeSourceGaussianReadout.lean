import AmpLean.NativeSourceTrajectoryReadout
import AmpLean.NativePrimitiveGaussianCovariance

/-! The full primitive Gaussian history has a literal core-weighted
pushforward law. Static planted--initial coordinates are preserved,
including their correlation. The factor covariance calculation is valid
for arbitrary rectangular factors and singular Gaussian histories. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2600000

section Readout
variable {M D : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [Fintype D]
    [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L)
    (C : ((m : M) → P m) → ℝ) (n : M) (H : ℕ)

noncomputable def nativeCoreWeightedSourceFactor
    (A : Matrix (GaussianStackIndex Unit (H*L)) D ℝ) :
    Matrix (Fin H × P n) D ℝ :=
  fun sa d => ∑ r : (m : {m : M // m ≠ n}) → P m,
    C ((Equiv.piSplitAt n P).symm (sa.2,r)) *
      A (nativeHorizonBlockIndex ord H sa.1 ((Equiv.piSplitAt n P).symm (sa.2,r))) d

theorem nativeSourceResidualReadout_gaussian_row
    (A : Matrix (GaussianStackIndex Unit (H*L)) D ℝ)
    (e : (P n ⊕ P n) → ℝ) (g : D → ℝ) :
    nativeSourceResidualReadout ord C n H
        (euclideanHistoryEquiv (P n ⊕ P n) (GaussianStackIndex Unit (H*L)) (e,A.mulVec g)) =
      euclideanHistoryEquiv (P n ⊕ P n) (Fin H × P n)
        (e,(nativeCoreWeightedSourceFactor ord C n H A).mulVec g) := by
  ext c
  cases c with
  | inl c => rfl
  | inr sa =>
      rw [nativeSourceResidualReadout_field]
      simp only [euclideanHistoryEquiv_field,nativeCoreWeightedSourceFactor,
        Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem nativeSourceResidualReadout_gaussian_law
    (η : Measure ((P n ⊕ P n) → ℝ))
    (A : Matrix (GaussianStackIndex Unit (H*L)) D ℝ) :
    (euclideanGaussianRowLaw η A).map (nativeSourceResidualReadout ord C n H) =
      euclideanGaussianRowLaw η (nativeCoreWeightedSourceFactor ord C n H A) := by
  unfold euclideanGaussianRowLaw
  rw [Measure.map_map (nativeSourceResidualReadout ord C n H).continuous.measurable
    (measurable_euclideanGaussianRow A)]
  congr 1
  funext eg
  exact nativeSourceResidualReadout_gaussian_row ord C n H A eg.1 eg.2

omit [∀ m, DecidableEq (P m)] in
theorem nativeCoreWeightedSourceFactor_covariance
    (A : Matrix (GaussianStackIndex Unit (H*L)) D ℝ)
    (s t : Fin H) (a b : P n) :
    (nativeCoreWeightedSourceFactor ord C n H A *
        (nativeCoreWeightedSourceFactor ord C n H A).transpose) (s,a) (t,b) =
      ∑ r : (m : {m : M // m ≠ n}) → P m,
        ∑ q : (m : {m : M // m ≠ n}) → P m,
          C ((Equiv.piSplitAt n P).symm (a,r)) *
            C ((Equiv.piSplitAt n P).symm (b,q)) *
            (A*A.transpose)
              (nativeHorizonBlockIndex ord H s ((Equiv.piSplitAt n P).symm (a,r)))
              (nativeHorizonBlockIndex ord H t ((Equiv.piSplitAt n P).symm (b,q))) := by
  classical
  simp only [Matrix.mul_apply,Matrix.transpose_apply,nativeCoreWeightedSourceFactor,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,q]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro d _
  ring

omit [∀ m, DecidableEq (P m)] in
theorem nativeCoreWeightedSourceFactor_native_covariance
    (α : M → ℝ) (Q : (m : M) → Matrix (Fin H × P m) (Fin H × P m) ℝ)
    (A : Matrix (GaussianStackIndex Unit (H*L)) D ℝ)
    (hA : ∀ s t r q, (A*A.transpose) (nativeHorizonBlockIndex ord H s r)
        (nativeHorizonBlockIndex ord H t q) =
      nativePrimitiveGaussianCovariance α Q n (s,r) (t,q)) :
    nativeCoreWeightedSourceFactor ord C n H A *
        (nativeCoreWeightedSourceFactor ord C n H A).transpose =
      nativeHistoryCovariance (nativeModeCore C n) (α n)
        (fun m : {m : M // m ≠ n} => Q m) := by
  ext sa tb
  rcases sa with ⟨s,a⟩
  rcases tb with ⟨t,b⟩
  rw [nativeCoreWeightedSourceFactor_covariance]
  simp_rw [hA]
  exact nativePrimitiveGaussianCovariance_core_weighted α Q C n s t a b

theorem nativeSourceResidualReadout_native_law
    (η : Measure ((P n ⊕ P n) → ℝ)) [SFinite η]
    (α : M → ℝ) (Q : (m : M) → Matrix (Fin H × P m) (Fin H × P m) ℝ)
    (A : Matrix (GaussianStackIndex Unit (H*L)) D ℝ)
    (B : Matrix (Fin H × P n) (Fin H × P n) ℝ)
    (hA : ∀ s t r q, (A*A.transpose) (nativeHorizonBlockIndex ord H s r)
        (nativeHorizonBlockIndex ord H t q) =
      nativePrimitiveGaussianCovariance α Q n (s,r) (t,q))
    (hB : B*B.transpose = nativeHistoryCovariance (nativeModeCore C n) (α n)
        (fun m : {m : M // m ≠ n} => Q m)) :
    (euclideanGaussianRowLaw η A).map (nativeSourceResidualReadout ord C n H) =
      euclideanGaussianRowLaw η B := by
  rw [nativeSourceResidualReadout_gaussian_law]
  apply euclideanGaussianRowLaw_eq_of_covariance_eq
  rw [nativeCoreWeightedSourceFactor_native_covariance ord C n H α Q A hA,hB]

end Readout
end AmpLean
