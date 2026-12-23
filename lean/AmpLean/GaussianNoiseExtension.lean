import AmpLean.GaussianOrthonormalLift

/-! Extend a prescribed Gaussian noise on its original probability space.
The complete external covariate array is retained. Its internal dependence
is unrestricted; only independence from the original noise is used. -/

open MeasureTheory ProbabilityTheory

namespace AmpLean
section NoiseExtension
variable {Ω Θ D R : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

noncomputable def gaussianExtendedNoise (B : Matrix R D ℝ) (G : Ω → R → ℝ)
    (z : Ω × (D → ℝ)) : D → ℝ :=
  gaussianOrthonormalLift B (G z.1,z.2)

omit [DecidableEq R] in
theorem measurable_gaussianExtendedNoise (B : Matrix R D ℝ)
    (G : Ω → R → ℝ) (hG : Measurable G) :
    Measurable (gaussianExtendedNoise B G) := by
  exact (measurable_gaussianOrthonormalLift B).comp
    ((hG.comp measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace Ω] in
theorem gaussianExtendedNoise_projection (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) (G : Ω → R → ℝ) (z : Ω × (D → ℝ)) :
    B.mulVec (gaussianExtendedNoise B G z) = G z.1 :=
  gaussianOrthonormalLift_projection B hB _

theorem gaussianExtendedNoise_covariate_joint_law
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) (e : Ω → Θ) (G : Ω → R → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector R) (hind : IndepFun e G μ) :
    (μ.prod (standardGaussianVector D)).map
      (fun z => (e z.1,gaussianExtendedNoise B G z)) =
      (μ.map e).prod (standardGaussianVector D) := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map
    he.aemeasurable hG.aemeasurable).mp hind
  have hp : (μ.prod (standardGaussianVector D)).map
      (fun z => ((e z.1,G z.1),z.2)) =
      ((μ.map e).prod (standardGaussianVector R)).prod (standardGaussianVector D) := by
    have h := Measure.map_prod_map μ (standardGaussianVector D) (he.prodMk hG) measurable_id
    rw [Measure.map_id, hpair, hnoise] at h
    exact h.symm
  let a := (MeasurableEquiv.prodAssoc :
    (Θ × (R → ℝ)) × (D → ℝ) ≃ᵐ Θ × ((R → ℝ) × (D → ℝ)))
  have ha : (μ.prod (standardGaussianVector D)).map
      (fun z => (e z.1,(G z.1,z.2))) =
      (μ.map e).prod ((standardGaussianVector R).prod (standardGaussianVector D)) := by
    calc
      _ = ((μ.prod (standardGaussianVector D)).map
          (fun z => ((e z.1,G z.1),z.2))).map a := by
        rw [Measure.map_map a.measurable
          (show Measurable (fun z : Ω × (D → ℝ) => ((e z.1,G z.1),z.2)) from
            (((he.prodMk hG).comp measurable_fst).prodMk measurable_snd))]
        rfl
      _ = _ := by rw [hp]; exact Measure.prodAssoc_prod
  have hl := ((MeasurePreserving.id (μ.map e)).prod
    (gaussianOrthonormalLift_law B hB)).map_eq
  calc
    _ = ((μ.prod (standardGaussianVector D)).map
        (fun z => (e z.1,(G z.1,z.2)))).map
        (Prod.map id (gaussianOrthonormalLift B)) := by
      rw [Measure.map_map (measurable_id.prodMap (measurable_gaussianOrthonormalLift B))
        (show Measurable (fun z : Ω × (D → ℝ) => (e z.1,(G z.1,z.2))) from
          ((he.comp measurable_fst).prodMk
            ((hG.comp measurable_fst).prodMk measurable_snd)))]
      rfl
    _ = _ := by rw [ha]; exact hl

theorem gaussianExtendedNoise_law
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) (G : Ω → R → ℝ) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector R) :
    (μ.prod (standardGaussianVector D)).map (gaussianExtendedNoise B G) =
      standardGaussianVector D := by
  have hp : (μ.prod (standardGaussianVector D)).map
      (fun z => (G z.1,z.2)) =
      (standardGaussianVector R).prod (standardGaussianVector D) := by
    have h := Measure.map_prod_map μ (standardGaussianVector D) hG measurable_id
    rw [Measure.map_id, hnoise] at h
    exact h.symm
  calc
    _ = ((μ.prod (standardGaussianVector D)).map
        (fun z => (G z.1,z.2))).map (gaussianOrthonormalLift B) := by
      rw [Measure.map_map (measurable_gaussianOrthonormalLift B)
        (show Measurable (fun z : Ω × (D → ℝ) => (G z.1,z.2)) from
          ((hG.comp measurable_fst).prodMk measurable_snd))]
      rfl
    _ = _ := by rw [hp]; exact (gaussianOrthonormalLift_law B hB).map_eq

theorem gaussianExtendedNoise_covariate_independent
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Matrix R D ℝ)
    (hB : B * B.transpose = 1) (e : Ω → Θ) (G : Ω → R → ℝ)
    (he : Measurable e) (hG : Measurable G)
    (hnoise : μ.map G = standardGaussianVector R) (hind : IndepFun e G μ) :
    IndepFun (fun z : Ω × (D → ℝ) => e z.1) (gaussianExtendedNoise B G)
      (μ.prod (standardGaussianVector D)) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (he.comp measurable_fst).aemeasurable
    (measurable_gaussianExtendedNoise B G hG).aemeasurable).mpr
  change (μ.prod (standardGaussianVector D)).map
      (fun z => (e z.1,gaussianExtendedNoise B G z)) =
    ((μ.prod (standardGaussianVector D)).map (fun z => e z.1)).prod
      ((μ.prod (standardGaussianVector D)).map (gaussianExtendedNoise B G))
  have hext : (μ.prod (standardGaussianVector D)).map (fun z => e z.1) = μ.map e := by
    have h := Measure.map_map he measurable_fst (μ := μ.prod (standardGaussianVector D))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h.symm
  rw [hext, gaussianExtendedNoise_law μ B hB G hG hnoise]
  exact gaussianExtendedNoise_covariate_joint_law μ B hB e G he hG hnoise hind

end NoiseExtension
end AmpLean
