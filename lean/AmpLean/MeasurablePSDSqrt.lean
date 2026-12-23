import AmpLean.GaussianAdaptive

/-! Measurable principal square roots, including singular covariances. The
argument uses uniqueness of the PSD square root and the measurable inverse of
the continuous, injective squaring map on the closed PSD cone. -/

open MeasureTheory

namespace AmpLean

theorem isClosed_matrix_posSemidef {D : Type*} [Fintype D] :
    IsClosed {A : Matrix D D ℝ | A.PosSemidef} := by
  have hH : IsClosed {A : Matrix D D ℝ | A.IsHermitian} := by
    exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hQ : IsClosed {A : Matrix D D ℝ | ∀ x : D → ℝ,
      0 ≤ dotProduct (star x) (A.mulVec x)} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_le continuous_const
    unfold dotProduct Matrix.mulVec
    fun_prop
  exact hH.inter hQ

/-- The spectral definition of the principal root is measurable even where
eigenvalues coincide or vanish. No measurable choice of eigenvectors is assumed. -/
theorem measurable_matrix_psd_sqrt {Θ D : Type*} [MeasurableSpace Θ]
    [Fintype D] [DecidableEq D] (A : Θ → Matrix D D ℝ)
    (hA : Measurable A) (hPSD : ∀ θ, (A θ).PosSemidef) :
    Measurable (fun θ => (hPSD θ).sqrt) := by
  letI : PolishSpace (Matrix D D ℝ) := inferInstanceAs (PolishSpace (D → D → ℝ))
  let P := {M : Matrix D D ℝ // M.PosSemidef}
  letI : PolishSpace P := (isClosed_matrix_posSemidef (D := D)).polishSpace
  letI : BorelSpace P := Subtype.borelSpace {M : Matrix D D ℝ | M.PosSemidef}
  let sq : P → Matrix D D ℝ := fun M => M.val ^ 2
  have hsq : Continuous sq := continuous_subtype_val.pow 2
  have hinj : Function.Injective sq := by
    intro A B h
    exact Subtype.ext (A.property.eq_of_sq_eq_sq B.property h)
  have he := hsq.measurableEmbedding hinj
  let root : Θ → P := fun θ => ⟨(hPSD θ).sqrt, (hPSD θ).posSemidef_sqrt⟩
  have hr : Measurable root := by
    apply he.measurable_comp_iff.mp
    simpa only [Function.comp_def, sq, root, Matrix.PosSemidef.sq_sqrt] using hA
  exact measurable_subtype_coe.comp hr

/-- A total measurable root: on non-PSD inputs it is zero. On a good history
event this agrees with the actual principal root, without hypotheses elsewhere. -/
noncomputable def totalPSDSqrt {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) : Matrix D D ℝ := by
  classical
  exact if h : A.PosSemidef then h.sqrt else 0

theorem totalPSDSqrt_of_posSemidef {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (hA : A.PosSemidef) : totalPSDSqrt A = hA.sqrt := by
  simp only [totalPSDSqrt, dif_pos hA]

theorem measurable_totalPSDSqrt {D : Type*} [Fintype D] [DecidableEq D] :
    Measurable (totalPSDSqrt : Matrix D D ℝ → Matrix D D ℝ) := by
  classical
  let P := {M : Matrix D D ℝ // M.PosSemidef}
  have hroot : Measurable (fun M : P => M.property.sqrt) :=
    measurable_matrix_psd_sqrt (fun M : P => M.val) measurable_subtype_coe
      (fun M => M.property)
  exact hroot.dite measurable_const isClosed_matrix_posSemidef.measurableSet

end AmpLean
