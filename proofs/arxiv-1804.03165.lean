import OMAStatements.S_arxiv_1804_03165
import Mathlib
open Finset MvPolynomial
open OMA.S_arxiv_1804_03165
 theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curvature
  classical
  have hx (k : I ⊕ I) : specialize a b n (X k) =
      Sum.elim X (fun i => ∑ j ∈ range n, X (a i) ^ j * X (b i) ^ (n - 1 - j)) k := by
    change eval₂ C _ (X k) = _
    simp
  have hs : specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [map_sum, map_mul, map_sub, hx, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_comm (_ - _) _, geom_sum₂_mul]
    rw [sum_sub_distrib, Equiv.sum_comp a (fun i : I => (X i : MvPolynomial I ℚ) ^ n),
      Equiv.sum_comp b (fun i : I => (X i : MvPolynomial I ℚ) ^ n), sub_self]
  rw [← Matrix.map_mul, curvature]
  apply _root_.funext
  intro i
  apply _root_.funext
  intro j
  change specialize a b n (if i = j then
    (∑ k : I, (X (Sum.inl (a k)) - X (Sum.inl (b k))) * X (Sum.inr k)) else 0) = 0
  split_ifs
  · exact hs
  · exact map_zero _
