import AmpLean.SourceDitherComparison
import AmpLean.SourceFillStability

/-! Fixed-horizon comparison of the actual zero-dither and filled/dithered
source paths on a common tensor event. The error recurrence is derived from
the updates. It does not assume contraction or a lower covariance bound. -/

open Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1800000

noncomputable def sourcePathErrorRadius (c b : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => c*sourcePathErrorRadius c b t+b

theorem sourcePathErrorRadius_eq_sum (c b : ℝ) (t : ℕ) :
    sourcePathErrorRadius c b t = b*∑ k ∈ Finset.range t, c^k := by
  induction t with
  | zero => simp [sourcePathErrorRadius]
  | succ t ih => rw [sourcePathErrorRadius, ih, geom_sum_succ]; ring

theorem sourcePathErrorRadius_nonneg (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (t : ℕ) :
    0 ≤ sourcePathErrorRadius c b t := by
  rw [sourcePathErrorRadius_eq_sum]
  positivity

theorem sourcePathErrorRadius_tendsto_zero (c : ℝ) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (t : ℕ) :
    Tendsto (fun k => sourcePathErrorRadius c (b k) t) atTop (𝓝 0) := by
  simpa only [sourcePathErrorRadius_eq_sum, zero_mul] using
    hb.mul_const (∑ j ∈ Finset.range t, c^j)

/-- The common localization radius controls all earlier queries, and the
next discrepancy is obtained from the actual row query and corrected response. -/
theorem sourceFilledDitherPath_error_bound
    {Θ D S J : Type} {C : S → Type*}
    [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype J] [DecidableEq J] [∀ s, Fintype (C s)] {p : ℕ}
    (hp : 0 < p) (e : (s : S) → Θ → D → C s → ℝ) (σ : D → S)
    (φ : (t : ℕ) → (s : S) → Option (GaussianStackIndex Unit t) →
      EuclideanSpace ℝ (C s ⊕ GaussianStackIndex Unit t) → ℝ)
    (T : ℕ) (δ ε τ : ℝ)
    (β β' : (t : ℕ) → GaussianStackIndex Unit t → S → ℝ)
    (κ : (Fin p → D) → J) (γ : J → ℝ) (G : (Fin p → D) → ℝ)
    (hγ : ∀ j, 0 ≤ γ j) (a : ℝ) (ha : 0 ≤ a) (hga : ∀ j, γ j ≤ a)
    (e0 : Θ) (z : D → Fin (T+1) → ℝ)
    (K : ℝ≥0) (R L B ρ Dnoise : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ : 0 ≤ τ)
    (hφ : ∀ t < T, ∀ s, LipschitzWith K (sourceFixedDitherMaps φ T 0 t s none))
    (hz : ∀ k, ‖sourceNormalizedVector (fun i => z i k)‖ ≤ Dnoise)
    (hβ : ∀ t < T, ∀ r s, |β t r s| ≤ B)
    (hβdiff : ∀ t < T, ∀ r s, |β t r s-β' t r s| ≤ ρ)
    (hgood : G ∈ labelTensorGood κ L) :
    let f0 := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0)
    let fd := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ)
    let H0 := sourceCorrectedPath f0 σ β (fun w => γ (κ w)) G (e0,z)
    let Hd := sourceCorrectedPath fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z)
    let A := (p : ℝ)^2*((Fintype.card J : ℝ)*a*L)*(max R 1)^(p-1)
    let F := (p : ℝ)*((Fintype.card J : ℝ)*Real.sqrt (ε*τ)*L)*R^(p-1)
    sourceHistorySize f0 T (H0 T) ≤ R → sourceHistorySize fd T (Hd T) ≤ R →
    ∀ t ≤ T, sourceHistoryError f0 fd t (H0 t) (Hd t) ≤
      sourcePathErrorRadius (1+(K : ℝ)*(1+A)+B)
        ((1+A)*Real.sqrt δ*Dnoise+F+ρ*R) t := by
  dsimp only
  intro hsize0 hsized
  let f0 := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T 0)
  let fd := sourceRowQueries (sourceDitherStaticRows (Fin (T+1)) e) σ (sourceFixedDitherMaps φ T δ)
  let H0 := sourceCorrectedPath f0 σ β (fun w => γ (κ w)) G (e0,z)
  let Hd := sourceCorrectedPath fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z)
  let A := (p : ℝ)^2*((Fintype.card J : ℝ)*a*L)*(max R 1)^(p-1)
  let F := (p : ℝ)*((Fintype.card J : ℝ)*Real.sqrt (ε*τ)*L)*R^(p-1)
  let c := 1+(K : ℝ)*(1+A)+B
  let b := (1+A)*Real.sqrt δ*Dnoise+F+ρ*R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change sourceHistorySize f0 T (H0 T) ≤ R at hsize0
  change sourceHistorySize fd T (Hd T) ≤ R at hsized
  change ∀ t ≤ T, sourceHistoryError f0 fd t (H0 t) (Hd t) ≤ sourcePathErrorRadius c b t
  intro t
  induction t with
  | zero =>
    intro ht
    simp [sourceHistoryError, sourceHistoryFieldError, sourceHistoryQueryError,
      sourcePathErrorRadius, GaussianStackIndex]
  | succ t ih =>
    intro ht
    have htT : t < T := by omega
    have hi := ih (by omega)
    let Δ := sourceHistoryError f0 fd t (H0 t) (Hd t)
    have hbounds := sourceHistoryError_bounds f0 fd t (H0 t) (Hd t)
    have he : gaussianHistoryInitial t (H0 t) = gaussianHistoryInitial t (Hd t) := by
      dsimp [H0, Hd]
      rw [sourceCorrectedPath_initial, sourceCorrectedPath_initial]
    have hz' : ‖sourceNormalizedVector (fun i =>
        (gaussianHistoryInitial t (Hd t)).2 i (sourceDitherTime T t none))‖ ≤ Dnoise := by
      dsimp [Hd]
      rw [sourceCorrectedPath_initial]
      exact hz _
    have hq := sourceFixedDitherQueries_sub_bound e σ φ T t δ (H0 t) (Hd t) K Dnoise
      (hφ t htT) he hz'
    have hqd : ‖sourceNormalizedVector (f0 t (H0 t)-fd t (Hd t))‖ ≤
        (K : ℝ)*Δ+Real.sqrt δ*Dnoise := hq.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hbounds.2.1 K.coe_nonneg) _)
    have hq0 := (sourceCorrectedPath_query_le_final_size f0 σ β
      (fun w => γ (κ w)) G (e0,z) t T htT).trans hsize0
    have hq1 := (sourceCorrectedPath_query_le_final_size fd σ β'
      (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z) t T htT).trans hsized
    have hqueries : sourceHistoryQuerySize fd t (Hd t) ≤ R := by
      have hs := (sourceCorrectedPath_size_monotone fd σ β'
        (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G (e0,z) htT.le).trans hsized
      have hf : 0 ≤ sourceHistoryFieldSize t (Hd t) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      change sourceHistoryFieldSize t (Hd t)+sourceHistoryQuerySize fd t (Hd t) ≤ R at hs
      linarith
    have hb := sourceFilledCorrectedResponse_sub_bound hp f0 fd σ β β' κ γ G
      hγ a ha hga t (H0 t) (Hd t) R L B ρ ε τ hL hB hρ hε hε1 hτ
      hq0 hq1 hgood (hβ t htT) (hβdiff t htT)
    change ‖sourceNormalizedVector
      (sourceCorrectedResponse f0 σ β (fun w => γ (κ w)) G t (H0 t) -
       sourceCorrectedResponse fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G t (Hd t))‖ ≤
      A*‖sourceNormalizedVector (f0 t (H0 t)-fd t (Hd t))‖+F+
        (B*sourceHistoryQueryError f0 fd t (H0 t) (Hd t)+ρ*sourceHistoryQuerySize fd t (Hd t)) at hb
    have hb' := hb.trans (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_left hqd hA) F)
      (add_le_add (mul_le_mul_of_nonneg_left hbounds.2.2 hB)
        (mul_le_mul_of_nonneg_left hqueries hρ)))
    change sourceHistoryError f0 fd (t+1)
      (H0 t, sourceCorrectedResponse f0 σ β (fun w => γ (κ w)) G t (H0 t))
      (Hd t, sourceCorrectedResponse fd σ β' (fun w => sameDegreeFillAmplitudes γ ε τ (κ w)) G t (Hd t)) ≤ _
    rw [sourceHistoryError_succ, sourcePathErrorRadius]
    calc
      _ ≤ Δ+((K : ℝ)*Δ+Real.sqrt δ*Dnoise)+
          (A*((K : ℝ)*Δ+Real.sqrt δ*Dnoise)+F+(B*Δ+ρ*R)) :=
        add_le_add (add_le_add_left hqd Δ) hb'
      _ = c*Δ+b := by dsimp [c,b]; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hi hc) b

theorem sourceFilledPath_error_scale_tendsto_zero
    (p : ℕ) (J : Type*) [Fintype J] (a L R Dnoise τ : ℝ) (K : ℝ≥0) (B : ℝ)
    (ε δ ρ : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) (T : ℕ) :
    let A := (p : ℝ)^2*((Fintype.card J : ℝ)*a*L)*(max R 1)^(p-1)
    Tendsto (fun k => sourcePathErrorRadius (1+(K : ℝ)*(1+A)+B)
      ((1+A)*Real.sqrt (δ k)*Dnoise+
        (p : ℝ)*((Fintype.card J : ℝ)*Real.sqrt (ε k*τ)*L)*R^(p-1)+ρ k*R) T)
      atTop (𝓝 0) := by
  dsimp only
  apply sourcePathErrorRadius_tendsto_zero
  have hd := (Real.continuous_sqrt.tendsto 0).comp hδ
  have he := (Real.continuous_sqrt.tendsto 0).comp
    (show Tendsto (fun k => ε k*τ) atTop (𝓝 0) by simpa using hε.mul_const τ)
  simpa only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
    (((hd.const_mul (1+(p : ℝ)^2*((Fintype.card J : ℝ)*a*L)*(max R 1)^(p-1))).mul_const Dnoise).add
      ((((he.const_mul (Fintype.card J : ℝ)).mul_const L).const_mul (p : ℝ)).mul_const (R^(p-1)))).add
        (hρ.mul_const R)

end AmpLean
