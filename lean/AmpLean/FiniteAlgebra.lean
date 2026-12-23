import Mathlib

/-!
Finite-sum algebra used in Appendix C. These lemmas are reusable ingredients;
they do NOT constitute a formalization of all of Proposition 4.1.
-/

namespace AmpLean

/-- Cartesian factorization for three finite ambient modes, with arbitrary
real inputs, including signed or zero entries. -/
theorem cartesian_inner_three
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (a x : I → ℝ) (b y : J → ℝ) (c z : K → ℝ) :
    (∑ i, ∑ j, ∑ k, (a i * b j * c k) * (x i * y j * z k)) =
      (∑ i, a i * x i) * (∑ j, b j * y j) * (∑ k, c k * z k) := by
  classical
  symm
  calc
    _ = ∑ i, ∑ j, ∑ k, (a i * x i) * (b j * y j) * (c k * z k) := by
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- A componentwise bilinear contraction; two complementary modes are present
in an order-three tensor. -/
def bilinearKernel
    {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (E : I → ℝ) (F : J → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * E i * F j

/-- Exact directional increment, not an asymptotic difference quotient.
Connecting the native core map and its Frechet derivative is a separate task. -/
theorem bilinearKernel_increment
    {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (E H : I → ℝ) (F : J → ℝ) (s : ℝ) :
    bilinearKernel C (fun i => E i + s * H i) F =
      bilinearKernel C E F + s * bilinearKernel C H F := by
  classical
  calc
    _ = ∑ i, ∑ j, (C i j * E i * F j + s * (C i j * H i * F j)) := by
      unfold bilinearKernel
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [bilinearKernel, Finset.sum_add_distrib, Finset.mul_sum]

/-- Mixed-time Gram transposition, without symmetry assumptions on X or Y. -/
theorem cross_gram_transpose
    {I P : Type*} [Fintype I] (X Y : I → P → ℝ) (a b : P) :
    (∑ i, X i a * Y i b) = ∑ i, Y i b * X i a := by
  apply Finset.sum_congr rfl
  intro i hi
  ring

end AmpLean
