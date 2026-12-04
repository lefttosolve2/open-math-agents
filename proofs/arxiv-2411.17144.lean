import OMAStatements.S_arxiv_2411_17144

open LaurentPolynomial

theorem tele_17144 (i p : ℕ) :
    (1 - T 1 : LaurentPolynomial ℤ) * ∑ j ∈ Finset.range p, T ((j : ℤ) - i) =
      T (-(i : ℤ)) - T ((p : ℤ) - i) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h : (T 1 : LaurentPolynomial ℤ) * T ((p : ℤ) - i) = T (((p + 1 : ℕ) : ℤ) - i) := by
      rw [← T_add]
      congr 1
      push_cast
      ring
    linear_combination (-1 : LaurentPolynomial ℤ) * h

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have hi : ∀ i ∈ Finset.range N,
      (1 - T (-1) : LaurentPolynomial ℤ) * (T (M + (parts i : ℤ) - i) - T (M - i)) =
        -(T M * ((1 - T 1) * (1 - T (-1)) *
          ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) := by
    intro i _
    have h := tele_17144 i (parts i)
    have e1 : (T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ) = T M * T ((parts i : ℤ) - i) := by
      rw [← T_add]
      ring_nf
    have e2 : (T (M - i) : LaurentPolynomial ℤ) = T M * T (-(i : ℤ)) := by
      rw [← T_add]
      ring_nf
    rw [e1, e2]
    linear_combination (T M * (1 - T (-1)) : LaurentPolynomial ℤ) * h
  rw [Finset.mul_sum, Finset.sum_congr rfl hi, Finset.sum_neg_distrib]
  simp only [← Finset.mul_sum]
  ring
