import AmpLean.MeasurablePSDSqrt

/-! Continuity of the principal matrix square root on the closed PSD cone,
including singular matrices. Row energies give compactness of the roots;
every subsequential limit is identified by positivity and the square identity.
No inverse or spectral lower bound is used. -/

open Filter
open scoped Topology

namespace AmpLean
set_option maxHeartbeats 1200000

section Root
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem matrix_psd_sqrt_row_energy (A : Matrix D D ℝ) (hA : A.PosSemidef) (i : D) :
    ∑ j, (hA.sqrt i j)^2 = A i i := by
  have hs : hA.sqrt.transpose = hA.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hA.posSemidef_sqrt.isHermitian
  have hij (j : D) : hA.sqrt j i = hA.sqrt i j := congrFun (congrFun hs i) j
  calc
    _ = (hA.sqrt * hA.sqrt) i i := by
      simp only [Matrix.mul_apply, hij, pow_two]
    _ = _ := by rw [hA.sqrt_mul_self]

theorem matrix_psd_sqrt_entry_sq_le (A : Matrix D D ℝ) (hA : A.PosSemidef) (i j : D) :
    (hA.sqrt i j)^2 ≤ A i i := by
  rw [← matrix_psd_sqrt_row_energy A hA i]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (hA.sqrt i k)) (Finset.mem_univ j)

theorem matrix_psd_sqrt_tendsto (Aseq : ℕ → Matrix D D ℝ) (A : Matrix D D ℝ)
    (hseq : ∀ n, (Aseq n).PosSemidef) (hA : A.PosSemidef)
    (hlim : Tendsto Aseq atTop (𝓝 A)) :
    Tendsto (fun n => (hseq n).sqrt) atTop (𝓝 hA.sqrt) := by
  letI : NormedAddCommGroup (Matrix D D ℝ) :=
    inferInstanceAs (NormedAddCommGroup (D → D → ℝ))
  letI : PartialOrder (Matrix D D ℝ) := inferInstanceAs (PartialOrder (D → D → ℝ))
  letI : CompactIccSpace (Matrix D D ℝ) := inferInstanceAs (CompactIccSpace (D → D → ℝ))
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto Aseq hlim).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (Aseq 0)).trans (hC _ ⟨0,rfl⟩)
  have hentry (n : ℕ) (i j : D) : |(hseq n).sqrt i j| ≤ Real.sqrt C := by
    have hdiag : Aseq n i i ≤ C := by
      calc
        _ ≤ |Aseq n i i| := le_abs_self _
        _ ≤ ‖Aseq n i‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Aseq n i) i
        _ ≤ ‖Aseq n‖ := norm_le_pi_norm _ i
        _ ≤ C := hC _ ⟨n,rfl⟩
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg C)).mp
    rw [sq_abs, Real.sq_sqrt hC0]
    exact (matrix_psd_sqrt_entry_sq_le (Aseq n) (hseq n) i j).trans hdiag
  let lo : Matrix D D ℝ := fun _ _ => -Real.sqrt C
  let hi : Matrix D D ℝ := fun _ _ => Real.sqrt C
  have hmem (n : ℕ) : (hseq n).sqrt ∈ Set.Icc lo hi := by
    constructor
    · intro i j
      exact (abs_le.mp (hentry n i j)).1
    · intro i j
      exact (abs_le.mp (hentry n i j)).2
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨M,hMmem,ms,hms,hM⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc lo hi)).tendsto_subseq
      (fun n => hmem (ns n))
  have hPSD : M.PosSemidef := isClosed_matrix_posSemidef.mem_of_tendsto hM
    (Filter.Eventually.of_forall (fun n => (hseq (ns (ms n))).posSemidef_sqrt))
  have hsquare : Tendsto (fun n => ((hseq (ns (ms n))).sqrt)^2) atTop (𝓝 (M^2)) := hM.pow 2
  have htarget : Tendsto (fun n => ((hseq (ns (ms n))).sqrt)^2) atTop (𝓝 A) := by
    simpa only [Matrix.PosSemidef.sq_sqrt] using hlim.comp (hns.comp hms.tendsto_atTop)
  have hroot : M = hA.sqrt := hPSD.eq_sqrt_of_sq_eq hA (tendsto_nhds_unique hsquare htarget)
  exact ⟨ms, by simpa only [hroot, Function.comp_def] using hM⟩

theorem totalPSDSqrt_tendsto (Aseq : ℕ → Matrix D D ℝ) (A : Matrix D D ℝ)
    (hseq : ∀ n, (Aseq n).PosSemidef) (hlim : Tendsto Aseq atTop (𝓝 A)) :
    Tendsto (fun n => totalPSDSqrt (Aseq n)) atTop (𝓝 (totalPSDSqrt A)) := by
  have hA : A.PosSemidef := isClosed_matrix_posSemidef.mem_of_tendsto hlim
    (Filter.Eventually.of_forall hseq)
  have he : (fun n => totalPSDSqrt (Aseq n)) = fun n => (hseq n).sqrt := by
    funext n
    exact totalPSDSqrt_of_posSemidef (Aseq n) (hseq n)
  rw [he, totalPSDSqrt_of_posSemidef A hA]
  exact matrix_psd_sqrt_tendsto Aseq A hseq hA hlim

theorem continuous_matrix_psd_sqrt :
    Continuous (fun A : {M : Matrix D D ℝ // M.PosSemidef} => A.property.sqrt) := by
  apply continuous_iff_seqContinuous.mpr
  intro Aseq A hlim
  exact matrix_psd_sqrt_tendsto (fun n => (Aseq n).val) A.val
    (fun n => (Aseq n).property) A.property
    (continuous_subtype_val.tendsto A |>.comp hlim)

theorem continuousOn_totalPSDSqrt :
    ContinuousOn (totalPSDSqrt : Matrix D D ℝ → Matrix D D ℝ) {A | A.PosSemidef} := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun A : {M : Matrix D D ℝ // M.PosSemidef} => totalPSDSqrt A.val)
  have he : (fun A : {M : Matrix D D ℝ // M.PosSemidef} => totalPSDSqrt A.val) =
      fun A => A.property.sqrt := by
    funext A
    exact totalPSDSqrt_of_posSemidef A.val A.property
  rw [he]
  exact continuous_matrix_psd_sqrt

end Root
end AmpLean
