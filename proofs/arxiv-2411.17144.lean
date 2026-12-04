import OMAStatements.S_arxiv_2411_17144
import Mathlib

theorem OMA.geom_aux (n : ℕ) (c : ℤ) :
    (1 - (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)) *
      ∑ j ∈ Finset.range n, LaurentPolynomial.T ((j : ℤ) + c) =
    LaurentPolynomial.T c - LaurentPolynomial.T ((n : ℤ) + c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (LaurentPolynomial.T (((n + 1 : ℕ) : ℤ) + c) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 1 * LaurentPolynomial.T ((n : ℤ) + c) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_range_succ, mul_add, ih, e]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have hS : (1 - (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i),
        LaurentPolynomial.T ((j : ℤ) - i)) =
      ∑ i ∈ Finset.range N, (LaurentPolynomial.T (-(i : ℤ)) -
        LaurentPolynomial.T ((parts i : ℤ) + -(i : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    have h := OMA.geom_aux (parts i) (-(i : ℤ))
    simpa [sub_eq_add_neg] using h
  have hL : (∑ i ∈ Finset.range N,
      ((LaurentPolynomial.T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ) -
        LaurentPolynomial.T (M - i))) =
      -(LaurentPolynomial.T M) * ∑ i ∈ Finset.range N, (LaurentPolynomial.T (-(i : ℤ)) -
        LaurentPolynomial.T ((parts i : ℤ) + -(i : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    have e1 : (LaurentPolynomial.T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T M * LaurentPolynomial.T ((parts i : ℤ) + -(i : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      ring
    have e2 : (LaurentPolynomial.T (M - i) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T M * LaurentPolynomial.T (-(i : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
    rw [e1, e2]
    ring
  rw [hL]
  linear_combination
    ((LaurentPolynomial.T M : LaurentPolynomial ℤ) * (1 - LaurentPolynomial.T (-1))) * hS
