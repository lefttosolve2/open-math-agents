import OMAStatements.S_arxiv_1804_03165
import Mathlib

open Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curvature
  have key : OMA.S_arxiv_1804_03165.specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [OMA.S_arxiv_1804_03165.specialize, map_sum, map_mul, map_sub, eval₂Hom_X',
      Sum.elim_inl, Sum.elim_inr]
    have geo : ∀ x y : MvPolynomial I ℚ,
        (x - y) * ∑ j ∈ range n, x ^ j * y ^ (n - 1 - j) = x ^ n - y ^ n :=
      fun x y => (Commute.all x y).mul_geom_sum₂ n
    simp only [geo]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n),
      Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n), sub_self]
  rw [← Matrix.map_mul, curvature, Matrix.scalar_apply, Matrix.diagonal_map (map_zero _)]
  simp only [key]
  exact Matrix.diagonal_zero
