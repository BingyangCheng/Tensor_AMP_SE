import AmpLean.NativePopulationConstruction
import AmpLean.NativeTrajectoryProjection
import AmpLean.SourceWassersteinInitialization

/-! A complete native population history is a Lipschitz readout of its
static pair and centered Gaussian history. The final denoised iterate is
included in the actual pushforward second-moment law. -/

open MeasureTheory
open scoped NNReal
namespace AmpLean
set_option maxHeartbeats 2200000

theorem nativeFiniteEuclideanReadout_lipschitz {E R : Type*}
    [PseudoMetricSpace E] [Fintype R] (g : E → R → ℝ)
    (hg : ∀ r, ∃ L : ℝ≥0, LipschitzWith L (fun x => g x r)) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x => euclideanStaticCoordinates R (g x)) := by
  classical
  choose L hL using hg
  let K : ℝ≥0 := ∑ r, L r
  have hp : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
    intro r
    apply (hL r).dist_le_mul x y |>.trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    exact_mod_cast (Finset.single_le_sum (fun i _ => (L i).coe_nonneg) (Finset.mem_univ r) :
      (L r : ℝ) ≤ ∑ i, (L i : ℝ))
  exact ⟨‖(euclideanStaticCoordinates R).toContinuousLinearMap‖₊*K,
    (euclideanStaticCoordinates R).lipschitz.comp hp⟩

noncomputable def nativePopulationTrajectory {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P T)) :
    EuclideanSpace ℝ (NativeTrajectoryIndex P T) :=
  euclideanStaticCoordinates (NativeTrajectoryIndex P T)
    (Sum.elim (nativePopulationPlanted T x) (Sum.elim
      (fun sp => nativePopulationIterate f Θ K T sp.1 x sp.2)
      (fun sp => nativePopulationField Θ T sp.1 x sp.2)))

theorem nativePopulationTrajectory_planted {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P T)) (p : P) :
    nativePopulationTrajectory f Θ K T x (Sum.inl p) = x (Sum.inl (Sum.inl p)) := rfl

theorem nativePopulationTrajectory_iterate {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P T)) (s : Fin (T+1)) (p : P) :
    nativePopulationTrajectory f Θ K T x (Sum.inr (Sum.inl (s,p))) =
      nativePopulationIterate f Θ K T s x p := rfl

theorem nativePopulationTrajectory_field {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T : ℕ)
    (x : EuclideanSpace ℝ (NativePopulationIndex P T)) (s : Fin T) (p : P) :
    nativePopulationTrajectory f Θ K T x (Sum.inr (Sum.inr (s,p))) =
      nativePopulationField Θ T s x p := rfl

theorem nativePopulationTrajectory_lipschitz {P : Type*} [Fintype P]
    (f : ℕ → EuclideanSpace ℝ P → NativeCovariance P → EuclideanSpace ℝ P)
    (Θ : ℕ → EuclideanSpace ℝ (P × P)) (K : ℕ → NativeCovariance P) (T : ℕ)
    (hf : ∀ s < T, NativeRowMapRegular (f s)) :
    ∃ L : ℝ≥0, LipschitzWith L (nativePopulationTrajectory f Θ K T) := by
  apply nativeFiniteEuclideanReadout_lipschitz
  intro r
  cases r with
  | inl p => exact ⟨1,euclidean_coordinate_lipschitz (Sum.inl (Sum.inl p))⟩
  | inr r =>
    cases r with
    | inl sp => exact nativePopulationIterate_coordinate_lipschitz f Θ K T hf sp.1 sp.2
    | inr sp =>
        refine ⟨‖nativePopulationField Θ T sp.1‖₊,?_⟩
        simpa only [one_mul] using (euclidean_coordinate_lipschitz sp.2).comp
          (nativePopulationField Θ T sp.1).lipschitz

section Law
variable {S : Type*} {P : S → Type*} [∀ n, Fintype (P n)]
    (η : (n : S) → Measure ((P n ⊕ P n) → ℝ)) [∀ n, IsProbabilityMeasure (η n)]
    (f : (n : S) → ℕ → EuclideanSpace ℝ (P n) → NativeCovariance (P n) → EuclideanSpace ℝ (P n))
    {T : ℕ} (z : NativePopulationStage P T)
    (hη : ∀ n, Integrable (fun e => ∑ c, (e c)^2) (η n))
    (hf : ∀ n s, s < T → NativeRowMapRegular (f n s))

noncomputable def nativePopulationTrajectoryLaw (n : S) :
    SecondMomentLaw (EuclideanSpace ℝ (NativeTrajectoryIndex (P n) T)) :=
  let g := nativePopulationTrajectory (f n) (fun t => z.mean t n) (fun t => z.covarianceInput t n) T
  let hg := nativePopulationTrajectory_lipschitz (f n) _ _ T (hf n)
  (gaussianHistorySecondMomentLaw (η n) (z.factor n) (hη n)).mapLipschitz
    g (Classical.choose hg) (Classical.choose_spec hg)

theorem nativePopulationTrajectoryLaw_measure (n : S) :
    (nativePopulationTrajectoryLaw η f z hη hf n).measure =
      (euclideanGaussianRowLaw (η n) (z.factor n)).map
        (nativePopulationTrajectory (f n) (fun t => z.mean t n) (fun t => z.covarianceInput t n) T) := rfl

end Law
end AmpLean
