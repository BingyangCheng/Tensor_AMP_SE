import AmpLean.SourceQueryMoments

/-! The original query-Gram event follows from the old row law and a positive
definite limiting query Gram. Positive definiteness here is the nondegenerate
source hypothesis, not a lower spectral bound for the final SE covariances. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace AmpLean
set_option maxHeartbeats 1000000

theorem matrix_abs_quadratic_entrywise_bound {R : Type*} [Fintype R]
    (E : Matrix R R ℝ) (x : R → ℝ) :
    |dotProduct x (E.mulVec x)| ≤ (∑ i, ∑ j, |E i j|) * dotProduct x x := by
  have hsq : (∑ i, (x i)^2) = dotProduct x x := by simp only [dotProduct, pow_two]
  have hcoord (i : R) : (x i)^2 ≤ dotProduct x x := by
    rw [← hsq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hprod (i j : R) : |x i*x j| ≤ dotProduct x x := by
    rw [abs_mul]
    have hi := hcoord i
    have hj := hcoord j
    nlinarith [sq_nonneg (|x i|-|x j|), sq_abs (x i), sq_abs (x j)]
  calc
    _ = |∑ i, ∑ j, E i j*(x i*x j)| := by
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ ∑ i, |∑ j, E i j*(x i*x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |E i j*(x i*x j)| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |E i j| * dotProduct x x := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

theorem matrix_posDef_loewner_bounds {R : Type*} [Fintype R] [DecidableEq R]
    (G : Matrix R R ℝ) (hG : G.PosDef) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧
      (G-l • (1 : Matrix R R ℝ)).PosSemidef ∧ (u • (1 : Matrix R R ℝ)-G).PosSemidef := by
  let ev := hG.isHermitian.eigenvalues
  have hev (i : R) : 0 < ev i := hG.eigenvalues_pos i
  let l : ℝ := (1+∑ i, (ev i)⁻¹)⁻¹
  let u : ℝ := 1+∑ i, ev i
  have hs : 0 ≤ ∑ i, (ev i)⁻¹ := Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hev i)).le)
  have ht : 0 ≤ ∑ i, ev i := Finset.sum_nonneg (fun i _ => (hev i).le)
  have hl : 0 < l := inv_pos.mpr (by linarith)
  have hlone : l ≤ 1 := by
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) ≤ 1+∑ i, (ev i)⁻¹ by linarith)
    simpa only [one_div, inv_one] using h
  have honeu : 1 ≤ u := by dsimp [u]; linarith
  have hlev (i : R) : l ≤ ev i := by
    have hi := Finset.single_le_sum (fun j _ => (inv_pos.mpr (hev j)).le) (Finset.mem_univ i)
    have h := one_div_le_one_div_of_le (inv_pos.mpr (hev i))
      (show (ev i)⁻¹ ≤ 1+∑ j, (ev j)⁻¹ by linarith)
    simpa only [one_div, inv_inv] using h
  have hevu (i : R) : ev i ≤ u := by
    have hi := Finset.single_le_sum (fun j _ => (hev j).le) (Finset.mem_univ i)
    dsimp [u]
    linarith
  let U : Matrix R R ℝ := hG.isHermitian.eigenvectorUnitary
  have hU : U*star U = 1 := unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have hspec : G = U*Matrix.diagonal ev*star U := by
    simpa [U, ev] using hG.isHermitian.spectral_theorem
  have hscalar (c : ℝ) : U*(c • (1 : Matrix R R ℝ))*star U = c • (1 : Matrix R R ℝ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  have hlow : G-l • (1 : Matrix R R ℝ) = U*Matrix.diagonal (fun i => ev i-l)*star U := by
    rw [← Matrix.diagonal_sub, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul,
      ← hspec, hscalar]
  have hupp : u • (1 : Matrix R R ℝ)-G = U*Matrix.diagonal (fun i => u-ev i)*star U := by
    rw [← Matrix.diagonal_sub, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul,
      ← hspec, hscalar]
  refine ⟨l, u, hl, hlone.trans honeu, ?_, ?_⟩
  · rw [hlow]
    exact (Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hlev i))).mul_mul_conjTranspose_same U
  · rw [hupp]
    exact (Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hevu i))).mul_mul_conjTranspose_same U

theorem matrix_posDef_bounds_nhds {R : Type*} [Fintype R] [DecidableEq R]
    (G : Matrix R R ℝ) (hG : G.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      {A : R → R → ℝ | Matrix.IsHermitian A →
        (Matrix.of A-a • (1 : Matrix R R ℝ)).PosSemidef ∧
          (b • (1 : Matrix R R ℝ)-Matrix.of A).PosSemidef} ∈ 𝓝 G := by
  obtain ⟨l, u, hl, hlu, hlow, hupp⟩ := matrix_posDef_loewner_bounds G hG
  refine ⟨l/2, u+l/2, half_pos hl, by linarith, ?_⟩
  have hc : Continuous (fun A : R → R → ℝ => ∑ i, ∑ j, |A i j-G i j|) := by fun_prop
  have hn : {A : R → R → ℝ | (∑ i, ∑ j, |A i j-G i j|) < l/2} ∈ 𝓝 G :=
    (isOpen_lt hc continuous_const).mem_nhds (by simpa using half_pos hl)
  filter_upwards [hn] with A hsmall
  intro hA
  have hid (c : ℝ) : (c • (1 : Matrix R R ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have hdelta (x : R → ℝ) :
      |dotProduct x ((Matrix.of A-G).mulVec x)| ≤ (l/2)*dotProduct x x := by
    have hxx : 0 ≤ dotProduct x x := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg x
    exact (matrix_abs_quadratic_entrywise_bound (Matrix.of A-G) x).trans
      (mul_le_mul_of_nonneg_right hsmall.le hxx)
  constructor
  · refine ⟨hA.sub (hid (l/2)), fun x => ?_⟩
    have h1 := hlow.2 x
    have h2 := (abs_le.mp (hdelta x)).1
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    linarith
  · refine ⟨(hid (u+l/2)).sub hA, fun x => ?_⟩
    have h1 := hupp.2 x
    have h2 := (abs_le.mp (hdelta x)).2
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    linarith

theorem sourceQueryGram_bad_probability_limit {Θ D : ℕ → Type*} {R : Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype R] [DecidableEq R]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (F : (n : ℕ) → Θ n → Matrix (D n) R ℝ) (G : Matrix R R ℝ)
    (hlim : ProbabilityLimit (E := R → R → ℝ) ν
      (fun n θ => (Fintype.card (D n) : ℝ)⁻¹ • ((F n θ).transpose*F n θ)) G)
    (hG : G.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hab, hn⟩ := matrix_posDef_bounds_nhds G hG
  refine ⟨a, b, ha, hab, ?_⟩
  have h := probabilityLimit_bad_neighborhood (E := R → R → ℝ) ν _ G hlim _ hn
  convert h using 1
  funext n
  congr 1
  ext θ
  have hsym : ((Fintype.card (D n) : ℝ)⁻¹ • ((F n θ).transpose*F n θ)).IsHermitian := by
    rw [← normalizedQueryMatrix_gram]
    simpa only [Matrix.conjTranspose, star_trivial, Matrix.map_id] using
      (Matrix.posSemidef_conjTranspose_mul_self (normalizedQueryMatrix (F n θ))).isHermitian
  simp only [sourceQueryGramEvent, Set.mem_compl_iff, Set.mem_setOf_eq, hsym, true_implies]
  rfl

theorem source_weighted_gram_posDef {R S : Type*} [Fintype R] [Fintype S] [Nonempty S]
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (P : S → Matrix R R ℝ) (hP : ∀ s, (P s).PosDef) :
    Matrix.PosDef (fun i j => ∑ s, lam s*P s i j) := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro s hs
    congr 1
    simpa only [star_trivial] using (hP s).isHermitian.apply i j
  · intro x hx
    have heq : dotProduct x (Matrix.mulVec (fun i j => ∑ s, lam s*P s i j) x) =
        ∑ s, lam s*dotProduct x ((P s).mulVec x) := by
      calc
        _ = ∑ i, ∑ j, ∑ s, lam s*(x i*(P s i j*x j)) := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro s hs
          ring
        _ = ∑ i, ∑ s, ∑ j, lam s*(x i*(P s i j*x j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
        _ = ∑ s, ∑ i, ∑ j, lam s*(x i*(P s i j*x j)) := Finset.sum_comm
        _ = _ := by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    simp only [star_trivial]
    rw [heq]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro s hs
    apply mul_pos (hlam s)
    simpa only [star_trivial] using (hP s).2 x hx

theorem source_query_gram_event_of_pl2 {Θ D : ℕ → Type*} {T S : Type*} {E : S → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S] [Nonempty S]
    [∀ s, SeminormedAddCommGroup (E s)] [∀ s, MeasurableSpace (E s)]
    (ν : (n : ℕ) → Measure (Θ n)) [∀ n, IsFiniteMeasure (ν n)]
    (σ : (n : ℕ) → D n → S) [∀ n s, Nonempty {i : D n // σ n i = s}]
    (H : (s : S) → (n : ℕ) → Θ n → {i : D n // σ n i = s} → E s)
    (ρ : (s : S) → Measure (E s))
    (hrow : ∀ s, PseudoLipschitzTwoRowLimit ν (H s) (ρ s))
    (φ : (s : S) → T → E s → ℝ) (Lφ : S → T → ℝ≥0)
    (hφ : ∀ s t, LipschitzWith (Lφ s t) (φ s t))
    (F : (n : ℕ) → Θ n → Matrix (D n) T ℝ)
    (hF : ∀ s n θ (i : {i : D n // σ n i = s}) t, F n θ i t = φ s t (H s n θ i))
    (lam : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hprop : ∀ s, Tendsto (fun n => sourceSpeciesProportion (σ n) s) atTop (𝓝 (lam s)))
    (hP : ∀ s, Matrix.PosDef (fun t u => ∫ x, φ s t x*φ s u x ∂ρ s)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      Tendsto (fun n => (ν n).real (sourceQueryGramEvent (F n) a b)ᶜ) atTop (𝓝 0) := by
  exact sourceQueryGram_bad_probability_limit ν F _
    (source_query_gram_limit_of_pl2 ν σ H ρ hrow φ Lφ hφ F hF lam hprop)
    (source_weighted_gram_posDef lam hlam _ hP)

end AmpLean
