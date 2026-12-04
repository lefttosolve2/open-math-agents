import OMAStatements.S_arxiv_2411_17144
open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have geo : ∀ p : ℕ, (1 - (T 1 : LaurentPolynomial ℤ)) *
      (∑ j ∈ Finset.range p, (T (j : ℤ) : LaurentPolynomial ℤ)) = 1 - T (p : ℤ) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have : (T ((p + 1 : ℕ) : ℤ) : LaurentPolynomial ℤ) = T 1 * T (p : ℤ) := by
        rw [← T_add]; congr 1; push_cast; ring
      rw [this]; ring
  have key : ∀ i : ℕ, (T M : LaurentPolynomial ℤ) * ((1 - T 1) * (1 - T (-1)) *
      (∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) =
      -((1 - T (-1)) * (T (M + (parts i : ℤ) - i) - T (M - i))) := by
    intro i
    have inner : (∑ j ∈ Finset.range (parts i), (T ((j : ℤ) - i) : LaurentPolynomial ℤ)) =
        T (-(i : ℤ)) * ∑ j ∈ Finset.range (parts i), T (j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← T_add]; congr 1; ring
    have e1 : (T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ) =
        T M * T (parts i : ℤ) * T (-(i : ℤ)) := by
      rw [← T_add, ← T_add]; congr 1
    have e2 : (T (M - i) : LaurentPolynomial ℤ) = T M * T (-(i : ℤ)) := by
      rw [← T_add]; congr 1
    rw [inner, e1, e2]
    linear_combination ((T M : LaurentPolynomial ℤ) * (1 - T (-1)) * T (-(i : ℤ))) * geo (parts i)
  have h1 : (T M : LaurentPolynomial ℤ) * ((1 - T 1) * (1 - T (-1)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) =
      -((1 - T (-1)) * (∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => key i)
  rw [mul_sub, mul_one, h1, sub_neg_eq_add]
