import AmpLean.NativeChannelSchedule
import AmpLean.NativeSerializedQueryDerivative

/-! Actual new scalar queries for the vector recursion. A fixed horizon
sets later new queries to zero. The initial block reads X0; later blocks
read only the immediately preceding block of corrected scalar answers. -/

open MeasureTheory
open scoped NNReal
namespace AmpLean
set_option maxHeartbeats 2200000
attribute [local irreducible] nativeSerializedQuery nativeSerializedQueryDerivative
  nativeSerializedField nativeCoreAnswerReadout nativeFieldJacobian
section MicroQueries
variable {M : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    {L : ℕ} (ord : ((n : M) → P n) ≃ Fin L) (hL : 0 < L)
    (C : ((n : M) → P n) → ℝ)
    (Θ : ℕ → (n : M) → EuclideanSpace ℝ (P n × P n))
    (K : ℕ → (n : M) → NativeCovariance (P n))
    (f : (n : M) → ℕ → EuclideanSpace ℝ (P n) →
      NativeCovariance (P n) → EuclideanSpace ℝ (P n)) (H : ℕ)

noncomputable def nativeNewMicroQuery (u : ℕ) (n : M)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit u)) : ℝ :=
  if u < H*L then
    if hu : 0 < u/L then
      nativeSerializedQuery C n (Θ (u/L-1) n) (K (u/L-1) n) (f n (u/L-1))
        (nativePriorBlockIndex ord hL u hu) (nativeMicroChannel ord hL u n) x
    else x (Sum.inl (Sum.inr (nativeMicroChannel ord hL u n)))
  else 0

noncomputable def nativeNewMicroQueryDerivative (u : ℕ) (n : M)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit u)) :
    (GaussianStackIndex Unit u → ℝ) →L[ℝ] ℝ :=
  if u < H*L then
    if hu : 0 < u/L then
      nativeSerializedQueryDerivative C n (Θ (u/L-1) n) (K (u/L-1) n) (f n (u/L-1))
        (nativePriorBlockIndex ord hL u hu) (nativeMicroChannel ord hL u n) x
    else 0
  else 0

theorem nativeNewMicroQuery_after_horizon (u : ℕ) (hu : H*L ≤ u) (n : M) :
    nativeNewMicroQuery ord hL C Θ K f H u n = fun _ => 0 := by
  funext x
  simp only [nativeNewMicroQuery,not_lt.mpr hu,if_false]

theorem nativeNewMicroQuery_initial (u : ℕ) (hu : u < H*L) (hzero : u/L = 0) (n : M)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit u)) :
    nativeNewMicroQuery ord hL C Θ K f H u n x =
      x (Sum.inl (Sum.inr (nativeMicroChannel ord hL u n))) := by
  simp [nativeNewMicroQuery,hu,hzero]

theorem nativeNewMicroQueryDerivative_basis (u : ℕ) (hu : u < H*L)
    (hpos : 0 < u/L) (n : M)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit u))
    (q : (m : M) → P m) :
    nativeNewMicroQueryDerivative ord hL C Θ K f H u n x
      (Pi.single (nativePriorBlockIndex ord hL u hpos q) 1) =
      C q * nativeFieldJacobian (f n (u/L-1))
        (nativeSerializedField C n (Θ (u/L-1) n) (nativePriorBlockIndex ord hL u hpos) x)
        (K (u/L-1) n) (q n,nativeMicroChannel ord hL u n) := by
  simp only [nativeNewMicroQueryDerivative,hu,if_true,dif_pos hpos]
  exact nativeSerializedQueryDerivative_basis C n _ _ _ _
    (nativePriorBlockIndex_injective ord hL u hpos) _ x q

theorem nativeNewMicroQueryDerivative_other_blocks (u : ℕ) (hu : u < H*L)
    (hpos : 0 < u/L) (n : M)
    (x : EuclideanSpace ℝ ((P n ⊕ P n) ⊕ GaussianStackIndex Unit u))
    (r : GaussianStackIndex Unit u) (hr : sourceStackClock u r/L ≠ u/L-1) :
    nativeNewMicroQueryDerivative ord hL C Θ K f H u n x (Pi.single r 1) = 0 := by
  simp only [nativeNewMicroQueryDerivative,hu,if_true,dif_pos hpos]
  apply nativeSerializedQueryDerivative_unused
  intro q hq
  apply hr
  rw [← hq,nativePriorBlockIndex_macro]

variable (hf : ∀ n t, t < H → NativeRowMapRegular (f n t))
include hf

theorem nativeNewMicroQuery_hasFDerivAt (u : ℕ) (n : M)
    (e : (P n ⊕ P n) → ℝ) (w : GaussianStackIndex Unit u → ℝ) :
    HasFDerivAt
      (fun v => nativeNewMicroQuery ord hL C Θ K f H u n
        (euclideanHistoryEquiv (P n ⊕ P n) (GaussianStackIndex Unit u) (e,v)))
      (nativeNewMicroQueryDerivative ord hL C Θ K f H u n
        (euclideanHistoryEquiv (P n ⊕ P n) (GaussianStackIndex Unit u) (e,w))) w := by
  by_cases hu : u < H*L
  · by_cases hp : 0 < u/L
    · simpa only [nativeNewMicroQuery,nativeNewMicroQueryDerivative,hu,if_true,dif_pos hp] using
        nativeSerializedQuery_hasFDerivAt C n (Θ (u/L-1) n) (K (u/L-1) n) (f n (u/L-1))
          (hf n (u/L-1) (by have ht := nativeMacro_lt_horizon hL H u hu; omega))
          (nativePriorBlockIndex ord hL u hp) (nativeMicroChannel ord hL u n) e w
    · simpa only [nativeNewMicroQuery,nativeNewMicroQueryDerivative,hu,if_true,dif_neg hp,
        euclideanHistoryEquiv_static] using
        (hasFDerivAt_const (𝕜 := ℝ) (e (Sum.inr (nativeMicroChannel ord hL u n))) w)
  · simpa only [nativeNewMicroQuery,nativeNewMicroQueryDerivative,hu,if_false] using
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) w)

theorem nativeNewMicroQuery_lipschitz (u : ℕ) (n : M) :
    ∃ A, LipschitzWith A (nativeNewMicroQuery ord hL C Θ K f H u n) := by
  by_cases hu : u < H*L
  · by_cases hp : 0 < u/L
    · obtain ⟨A,hA⟩ :=
        nativeSerializedQuery_lipschitz C n (Θ (u/L-1) n) (K (u/L-1) n) (f n (u/L-1))
          (hf n (u/L-1) (by have ht := nativeMacro_lt_horizon hL H u hu; omega))
          (nativePriorBlockIndex ord hL u hp) (nativeMicroChannel ord hL u n)
      refine ⟨A,?_⟩
      change LipschitzWith A (fun x => nativeNewMicroQuery ord hL C Θ K f H u n x)
      simpa only [nativeNewMicroQuery,hu,if_true,dif_pos hp] using hA
    · refine ⟨1,?_⟩
      change LipschitzWith 1 (fun x => nativeNewMicroQuery ord hL C Θ K f H u n x)
      simpa only [nativeNewMicroQuery,hu,if_true,dif_neg hp] using
        (euclidean_coordinate_lipschitz
          (Sum.inl (Sum.inr (nativeMicroChannel ord hL u n)) :
            (P n ⊕ P n) ⊕ GaussianStackIndex Unit u))
  · refine ⟨0,?_⟩
    change LipschitzWith 0 (fun x => nativeNewMicroQuery ord hL C Θ K f H u n x)
    simpa only [nativeNewMicroQuery,hu,if_false] using (LipschitzWith.const (0 : ℝ))

theorem nativeNewMicroQueryDerivative_lipschitz (u : ℕ) (n : M) :
    ∃ A, LipschitzWith A (nativeNewMicroQueryDerivative ord hL C Θ K f H u n) := by
  by_cases hu : u < H*L
  · by_cases hp : 0 < u/L
    · obtain ⟨A,hA⟩ :=
        nativeSerializedQueryDerivative_lipschitz C n (Θ (u/L-1) n) (K (u/L-1) n) (f n (u/L-1))
          (hf n (u/L-1) (by have ht := nativeMacro_lt_horizon hL H u hu; omega))
          (nativePriorBlockIndex ord hL u hp) (nativeMicroChannel ord hL u n)
      refine ⟨A,?_⟩
      change LipschitzWith A (fun x => nativeNewMicroQueryDerivative ord hL C Θ K f H u n x)
      simpa only [nativeNewMicroQueryDerivative,hu,if_true,dif_pos hp] using hA
    · refine ⟨0,?_⟩
      change LipschitzWith 0 (fun x => nativeNewMicroQueryDerivative ord hL C Θ K f H u n x)
      simpa only [nativeNewMicroQueryDerivative,hu,if_true,dif_neg hp] using
        (LipschitzWith.const (0 : (GaussianStackIndex Unit u → ℝ) →L[ℝ] ℝ))
  · refine ⟨0,?_⟩
    change LipschitzWith 0 (fun x => nativeNewMicroQueryDerivative ord hL C Θ K f H u n x)
    simpa only [nativeNewMicroQueryDerivative,hu,if_false] using
      (LipschitzWith.const (0 : (GaussianStackIndex Unit u → ℝ) →L[ℝ] ℝ))

theorem nativeNewMicroQueryDerivative_bound (u : ℕ) (n : M) :
    ∃ B : ℝ≥0, ∀ x, ‖nativeNewMicroQueryDerivative ord hL C Θ K f H u n x‖₊ ≤ B := by
  by_cases hu : u < H*L
  · by_cases hp : 0 < u/L
    · simpa only [nativeNewMicroQueryDerivative,hu,if_true,dif_pos hp] using
        nativeSerializedQueryDerivative_bound C n (Θ (u/L-1) n) (K (u/L-1) n) (f n (u/L-1))
          (hf n (u/L-1) (by have ht := nativeMacro_lt_horizon hL H u hu; omega))
          (nativePriorBlockIndex ord hL u hp) (nativeMicroChannel ord hL u n)
    · exact ⟨0,by simp [nativeNewMicroQueryDerivative,hu,hp]⟩
  · exact ⟨0,by simp [nativeNewMicroQueryDerivative,hu]⟩

end MicroQueries
end AmpLean
