import AmpLean.GaussianPrefixMoments
import AmpLean.SourceCausalCoordinates
import AmpLean.SourceHistoryCovariance

/-! Full population reactions along causal Gaussian history prefixes.
Both factors in the reaction are transported: weighted query overlaps
determine the covariance Hessian, and the chain rule determines the
expected derivatives. No coefficient-prefix identity is assumed. -/

open MeasureTheory

namespace AmpLean
set_option maxHeartbeats 1000000

noncomputable def sourceGaussianQueryOverlap {R D S J : Type*} {C : S → Type*}
    [Fintype R] [Fintype D] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) (L : S → Matrix R D ℝ)
    (lam : S → ℝ) (φ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → ℝ) :
    J → J → S → ℝ :=
  fun l k s => lam s * ∫ x, φ s l x * φ s k x ∂euclideanGaussianRowLaw (η s) (L s)

noncomputable def sourceGaussianQueryDerivative {R D S J : Type*} {C : S → Type*}
    [Fintype R] [DecidableEq R] [Fintype D] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) (L : S → Matrix R D ℝ)
    (dφ : (s : S) → J → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ) :
    S → J → R → ℝ :=
  fun s l r => ∫ x, dφ s l x (Pi.single r 1) ∂euclideanGaussianRowLaw (η s) (L s)

noncomputable def sourceGaussianPopulationReaction {R D S : Type*} {C : S → Type*}
    [Fintype R] [DecidableEq R] [Fintype D] [Fintype S] [DecidableEq S]
    [∀ s, Fintype (C s)] {p : ℕ}
    (η : (s : S) → Measure (C s → ℝ)) (L : S → Matrix R D ℝ)
    (γ : (Fin p → S) → ℝ) (lam : S → ℝ)
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (dφ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ) :
    Option R → R → S → ℝ :=
  sourcePopulationReaction γ lam (sourceGaussianQueryOverlap η L lam φ)
    (sourceGaussianQueryDerivative η L dφ)

section Prefix

variable {R S : Type} {D E : Type*} {C : S → Type*}
    [Fintype R] [DecidableEq R] [Fintype D] [Fintype E] [∀ s, Fintype (C s)]
    (η : (s : S) → Measure (C s → ℝ)) [∀ s, SFinite (η s)]
    (A : S → Matrix (R ⊕ Unit) D ℝ) (B : S → Matrix R E ℝ)
    (hcov : ∀ s r u, (A s * (A s).transpose) (Sum.inl r) (Sum.inl u) =
      (B s * (B s).transpose) r u)
    (lam : S → ℝ)
    (φ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → ℝ)
    (ψ : (s : S) → Option (R ⊕ Unit) → EuclideanSpace ℝ (C s ⊕ (R ⊕ Unit)) → ℝ)
    (hφ : ∀ s l, Measurable (φ s l))
    (hprefix : ∀ s l x, ψ s (some (sourceNewQueryIndex R l)) x =
      φ s l (euclideanHistoryRestrict (C s) R (R ⊕ Unit) Sum.inl x))

include hcov hφ hprefix

omit [DecidableEq R] in
theorem source_gaussian_query_overlap_prefix (l k : Option R) :
    sourceGaussianQueryOverlap η A lam ψ
        (some (sourceNewQueryIndex R l)) (some (sourceNewQueryIndex R k)) =
      sourceGaussianQueryOverlap η B lam φ l k := by
  funext s
  unfold sourceGaussianQueryOverlap
  simp_rw [hprefix]
  rw [euclideanGaussian_query_product_prefix (η s) (A s) (B s) Sum.inl (hcov s)
    (φ s l) (φ s k) (hφ s l) (hφ s k)]

variable [Fintype S] [DecidableEq S] {p : ℕ} (γ : (Fin p → S) → ℝ)

omit [DecidableEq R] in
/-- The next old-history covariance kernel equals the preceding full
kernel, including the response to the formerly new query. -/
theorem source_gaussian_history_kernel_prefix (s : S) (l k : Option R) :
    sourceMomentKernel γ (sourceGaussianQueryOverlap η A lam ψ) s
        (sourceNewQueryIndex R l) (sourceNewQueryIndex R k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η B lam φ) s l k := by
  unfold sourceMomentKernel sourceFullMomentKernel
  rw [source_gaussian_query_overlap_prefix η A B hcov lam φ ψ hφ hprefix]

omit hcov [DecidableEq R] in
/-- A covariance produced by the preceding full source kernel is already
the correct old-history covariance at the next step. The Gaussian prefix
condition used above is derived from the two given covariance identities. -/
theorem source_gaussian_next_covariance_consistent
    (hold : ∀ s, B s * (B s).transpose =
      sourceMomentKernel γ (sourceGaussianQueryOverlap η B lam φ) s)
    (hnext : ∀ s l k, (A s * (A s).transpose)
        (sourceNewQueryIndex R l) (sourceNewQueryIndex R k) =
      sourceFullMomentKernel γ (sourceGaussianQueryOverlap η B lam φ) s l k) :
    ∀ s, A s * (A s).transpose =
      sourceMomentKernel γ (sourceGaussianQueryOverlap η A lam ψ) s := by
  have hc : ∀ s r u, (A s * (A s).transpose) (Sum.inl r) (Sum.inl u) =
      (B s * (B s).transpose) r u := by
    intro s r u
    calc
      _ = sourceFullMomentKernel γ (sourceGaussianQueryOverlap η B lam φ)
          s (some r) (some u) := hnext s (some r) (some u)
      _ = (B s * (B s).transpose) r u := (congrFun (congrFun (hold s) r) u).symm
  intro s
  funext r u
  obtain ⟨l, rfl⟩ := (sourceNewQueryIndex R).surjective r
  obtain ⟨k, rfl⟩ := (sourceNewQueryIndex R).surjective u
  exact (hnext s l k).trans
    (source_gaussian_history_kernel_prefix η A B hc lam φ ψ hφ hprefix γ s l k).symm

/-- The complete Hessian-weighted reaction, not merely its derivative
factor, preserves every old coefficient and vanishes on the new coordinate. -/
theorem source_gaussian_population_reaction_prefix
    (dφ : (s : S) → Option R → EuclideanSpace ℝ (C s ⊕ R) → (R → ℝ) →L[ℝ] ℝ)
    (dψ : (s : S) → Option (R ⊕ Unit) → EuclideanSpace ℝ (C s ⊕ (R ⊕ Unit)) →
      ((R ⊕ Unit) → ℝ) →L[ℝ] ℝ)
    (hdm : ∀ s l, Measurable (dφ s l))
    (hd : ∀ s l e w, HasFDerivAt (fun v => φ s l (euclideanHistoryEquiv (C s) R (e,v)))
      (dφ s l (euclideanHistoryEquiv (C s) R (e,w))) w)
    (hd' : ∀ s l e w, HasFDerivAt
      (fun v => ψ s l (euclideanHistoryEquiv (C s) (R ⊕ Unit) (e,v)))
      (dψ s l (euclideanHistoryEquiv (C s) (R ⊕ Unit) (e,w))) w) :
    (∀ l r s, sourceGaussianPopulationReaction η A γ lam ψ dψ
        (some (sourceNewQueryIndex R l)) (Sum.inl r) s =
      sourceGaussianPopulationReaction η B γ lam φ dφ l r s) ∧
    (∀ l s, sourceGaussianPopulationReaction η A γ lam ψ dψ
      (some (sourceNewQueryIndex R l)) (Sum.inr ()) s = 0) := by
  have hj : ∀ s l,
      (∀ r, sourceGaussianQueryDerivative η A dψ s (some (sourceNewQueryIndex R l))
          (Sum.inl r) = sourceGaussianQueryDerivative η B dφ s l r) ∧
      sourceGaussianQueryDerivative η A dψ s (some (sourceNewQueryIndex R l))
        (Sum.inr ()) = 0 := by
    intro s l
    apply euclideanGaussian_expected_derivatives_prefix (η s) (A s) (B s) (hcov s)
      (φ s l) (dφ s l) (dψ s (some (sourceNewQueryIndex R l))) (hdm s l) (hd s l)
    intro e w
    simpa only [hprefix] using hd' s (some (sourceNewQueryIndex R l)) e w
  constructor
  · intro l r s
    unfold sourceGaussianPopulationReaction sourcePopulationReaction
    have hQ := source_gaussian_query_overlap_prefix η A B hcov lam φ ψ hφ hprefix l (some r)
    change sourceGaussianQueryOverlap η A lam ψ
        (some (sourceNewQueryIndex R l)) (some (Sum.inl r)) =
      sourceGaussianQueryOverlap η B lam φ l (some r) at hQ
    rw [hQ]
    apply Finset.sum_congr rfl
    intro v _
    rw [(hj v l).1 r]
  · intro l s
    unfold sourceGaussianPopulationReaction sourcePopulationReaction
    apply Finset.sum_eq_zero
    intro v _
    rw [(hj v l).2, mul_zero]

end Prefix
end AmpLean
