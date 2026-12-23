import AmpLean.NativeTrajectoryProjection

/-! Complete native history row laws determine every cross-time iterate
overlap, with the same channel orientation as the empirical cross Gram. -/

open MeasureTheory Filter
open scoped Topology
namespace AmpLean
set_option maxHeartbeats 1000000

noncomputable def nativeTrajectoryIterateMoment {P : Type*} [Fintype P] {T : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (NativeTrajectoryIndex P T)))
    (s t : Fin (T+1)) : EuclideanSpace ℝ (P × P) :=
  matrixEuclidean (fun a b => ∫ x,
    x (Sum.inr (Sum.inl (s,a))) * x (Sum.inr (Sum.inl (t,b))) ∂ρ)

theorem nativeTrajectoryIterateOverlap_limit
    {Sample : ℕ → Type*} {S : Type*} {I : ℕ → S → Type*} {P : S → Type*}
    [∀ k, MeasurableSpace (Sample k)] [∀ k n, Fintype (I k n)]
    [∀ n, Fintype (P n)]
    (μ : (k : ℕ) → Measure (Sample k)) [∀ k, IsFiniteMeasure (μ k)]
    (A : (k : ℕ) → Sample k → NativeArrays (I k) P)
    (z : (k : ℕ) → Sample k → ℕ → NativeAMPState (I k) P) (n : S) (T : ℕ)
    (ρ : Measure (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)))
    (hrow : PseudoLipschitzTwoRowLimit μ
      (fun k ω => nativeTrajectoryRow (A k ω) (z k ω) n T) ρ)
    (s t : Fin (T+1)) :
    ProbabilityLimit μ (fun k ω => nativeOverlap ((z k ω s.val).current n)
      ((z k ω t.val).current n)) (nativeTrajectoryIterateMoment ρ s t) := by
  apply probabilityLimit_euclidean_coordinates
  intro ab
  exact hrow (fun x => x (Sum.inr (Sum.inl (s,ab.1))) *
      x (Sum.inr (Sum.inl (t,ab.2)))) 1
    (pseudoLipschitzTwo_coordinate_product _ _)

theorem nativeAMPPath_history_consistent
    {S : Type*} {I P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (I n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) :
    NativePathHistoryConsistent (nativeAMPPath C α hα f A X₀ H) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem nativeAMPPath_saved_covariance
    {S : Type*} {I P : S → Type*}
    [Fintype S] [DecidableEq S] [∀ n, Fintype (I n)]
    [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)]
    (C : ((n : S) → P n) → ℝ) (α : S → ℝ) (hα : ∀ n, 0 ≤ α n)
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    (A X₀ : NativeArrays I P) (H : NativeArrays I P → NativeArrays I P) (t : ℕ) (n : S) :
    (nativeAMPPath C α hα f A X₀ H (t+1)).previousCovariance n =
      nativeEmpiricalCovariance C α hα (nativeAMPPath C α hα f A X₀ H t).current n := rfl

end AmpLean
