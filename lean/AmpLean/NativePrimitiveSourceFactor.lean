import AmpLean.NativeSourceGaussianReadout
import AmpLean.NativePopulationConstruction

/-! A primitive source Gaussian factor is constructed from the actual
native iterate Grams. Its core readout has the complete constructed native
row law. This construction alone does not identify the canonical source
population; that requires its chronological covariance recursion. -/

open MeasureTheory
namespace AmpLean
set_option maxHeartbeats 2600000

section Factor
variable {M : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L) (H : ℕ)
    (α : M → ℝ) (Q : (m : M) → Matrix (Fin H × P m) (Fin H × P m) ℝ)

noncomputable def nativePrimitiveSourceFactor (n : M) :
    Matrix (GaussianStackIndex Unit (H*L)) (Fin H × ((m : M) → P m)) ℝ :=
  (totalPSDSqrt (nativePrimitiveGaussianCovariance α Q n)).submatrix
    (nativeHorizonBlockEquiv ord hL H).symm id

theorem nativePrimitiveSourceFactor_covariance (n : M) (hα : 0 ≤ α n)
    (hQ : ∀ m, (Q m).PosSemidef)
    (s t : Fin H) (r q : (m : M) → P m) :
    (nativePrimitiveSourceFactor ord hL H α Q n *
        (nativePrimitiveSourceFactor ord hL H α Q n).transpose)
      (nativeHorizonBlockIndex ord H s r) (nativeHorizonBlockIndex ord H t q) =
      nativePrimitiveGaussianCovariance α Q n (s,r) (t,q) := by
  have hK := nativePrimitiveGaussianCovariance_posSemidef α Q n hα hQ
  have ht : hK.sqrt.transpose = hK.sqrt := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose,star_trivial] using
      hK.posSemidef_sqrt.isHermitian
  have hroot : totalPSDSqrt (nativePrimitiveGaussianCovariance α Q n) *
      (totalPSDSqrt (nativePrimitiveGaussianCovariance α Q n)).transpose =
        nativePrimitiveGaussianCovariance α Q n := by
    rw [totalPSDSqrt_of_posSemidef _ hK,ht,hK.sqrt_mul_self]
  have hinv (s : Fin H) (r : (m : M) → P m) :
      (nativeHorizonBlockEquiv ord hL H).symm (nativeHorizonBlockIndex ord H s r) = (s,r) :=
    (nativeHorizonBlockEquiv ord hL H).symm_apply_apply (s,r)
  simpa only [nativePrimitiveSourceFactor,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.submatrix_apply,hinv,id_eq] using
      congrFun (congrFun hroot (s,r)) (t,q)

theorem nativePrimitiveSourceFactor_native_law
    (C : ((m : M) → P m) → ℝ) (n : M)
    (η : Measure ((P n ⊕ P n) → ℝ)) [SFinite η]
    (hα : 0 ≤ α n) (hQ : ∀ m, (Q m).PosSemidef)
    (B : Matrix (Fin H × P n) (Fin H × P n) ℝ)
    (hB : B*B.transpose = nativeHistoryCovariance (nativeModeCore C n) (α n)
      (fun m : {m : M // m ≠ n} => Q m)) :
    (euclideanGaussianRowLaw η (nativePrimitiveSourceFactor ord hL H α Q n)).map
        (nativeSourceResidualReadout ord C n H) = euclideanGaussianRowLaw η B :=
  nativeSourceResidualReadout_native_law ord C n H η α Q _ B
    (nativePrimitiveSourceFactor_covariance ord hL H α Q n hα hQ) hB

end Factor

section Constructed
variable {M : Type*} {P : M → Type*}
    [Fintype M] [DecidableEq M] [∀ m, Fintype (P m)] [∀ m, DecidableEq (P m)]
    {L : ℕ} (ord : ((m : M) → P m) ≃ Fin L) (hL : 0 < L)
    (C : ((m : M) → P m) → ℝ) (α : M → ℝ) (hα : ∀ m, 0 ≤ α m)
    (η : (m : M) → Measure ((P m ⊕ P m) → ℝ)) [∀ m, IsProbabilityMeasure (η m)]
    (f : (m : M) → ℕ → EuclideanSpace ℝ (P m) → NativeCovariance (P m) → EuclideanSpace ℝ (P m))
    (hη : ∀ m, Integrable (fun e => ∑ c, (e c)^2) (η m)) (H : ℕ)
    (hf : ∀ m t, t < H → NativeRowMapRegular (f m t))

noncomputable def nativeConstructedPrimitiveGram (m : M) :
    Matrix (Fin H × P m) (Fin H × P m) ℝ :=
  (nativePopulationIterateGram η f
    (nativePopulationStageUpTo C α η f hη hα H hf H le_rfl) m).submatrix
      (fun sp => (sp.1.castSucc,sp.2)) (fun sp => (sp.1.castSucc,sp.2))

omit [∀ m, DecidableEq (P m)] in
theorem nativeConstructedPrimitiveGram_posSemidef (m : M) :
    (nativeConstructedPrimitiveGram C α hα η f hη H hf m).PosSemidef := by
  let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl
  have hG : (nativePopulationIterateGram η f z m).PosSemidef := by
    simpa only [nativePopulationIterateGram,one_mul] using
      weightedIntegralQueryGram_posSemidef (euclideanGaussianRowLaw (η m) (z.factor m))
        (fun sp : Fin (H+1) × P m => fun x =>
          nativePopulationIterate (f m) (fun t => z.mean t m) (fun t => z.covarianceInput t m) H sp.1 x sp.2)
        (fun sp tq => nativePopulationIterate_product_integrable η f z hη hf m sp.1 tq.1 sp.2 tq.2)
        1 zero_le_one
  exact hG.submatrix (fun sp : Fin H × P m => (sp.1.castSucc,sp.2))

theorem nativeConstructedPrimitiveFactor_native_law (n : M) :
    let z := nativePopulationStageUpTo C α η f hη hα H hf H le_rfl;
    (euclideanGaussianRowLaw (η n) (nativePrimitiveSourceFactor ord hL H α
      (nativeConstructedPrimitiveGram C α hα η f hη H hf) n)).map
        (nativeSourceResidualReadout ord C n H) = euclideanGaussianRowLaw (η n) (z.factor n) := by
  dsimp only
  apply nativePrimitiveSourceFactor_native_law ord hL H α _ C n (η n) (hα n)
    (nativeConstructedPrimitiveGram_posSemidef C α hα η f hη H hf)
  ext sa tb
  exact (nativePopulationStageUpTo_consistent C α η f hη hα H hf H le_rfl).1 n sa tb

end Constructed
end AmpLean
