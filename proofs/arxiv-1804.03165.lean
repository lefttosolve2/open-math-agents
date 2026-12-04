import OMAStatements.S_arxiv_1804_03165
import Mathlib

open Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d hc
  rw [← Matrix.map_mul, hc, Matrix.scalar_apply, Matrix.diagonal_map (map_zero _)]
  have key : OMA.S_arxiv_1804_03165.specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [map_sum, map_mul, map_sub, OMA.S_arxiv_1804_03165.specialize, coe_eval₂Hom,
      eval₂_X, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ i : I, (X (a i) - X (b i) : MvPolynomial I ℚ) *
        (∑ j ∈ range n, X (a (a i)) ^ j * X (b (a i)) ^ (n - 1 - j)) = 0 ∨ True := fun _ => Or.inr trivial
    have h2 : ∀ i : I, ((X (a i) - X (b i)) : MvPolynomial I ℚ) *
        (∑ j ∈ range n, X (a i) ^ j * X (b i) ^ (n - 1 - j)) = X (a i) ^ n - X (b i) ^ n := by
      intro i
      rw [mul_comm, geom_sum₂_mul]
    simp only [h2, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n),
      Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n), sub_self]
  simp only [key]
  exact Matrix.diagonal_zero
