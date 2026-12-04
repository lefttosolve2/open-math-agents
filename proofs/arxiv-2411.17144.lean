import OMAStatements.S_arxiv_2411_17144

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have htele : ∀ (i p : ℕ),
      (1 - (T 1 : LaurentPolynomial ℤ)) * (∑ j ∈ Finset.range p, (T ((j : ℤ) - (i : ℤ)) : LaurentPolynomial ℤ)) =
        T (-(i : ℤ)) - T ((p : ℤ) - (i : ℤ)) := by
    intro i p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : (1 - (T 1 : LaurentPolynomial ℤ)) * T ((p : ℤ) - (i : ℤ)) =
          T ((p : ℤ) - (i : ℤ)) - T (((p + 1 : ℕ) : ℤ) - (i : ℤ)) := by
        rw [sub_mul, one_mul, ← T_add]
        congr 2
        push_cast; ring
      rw [hstep]
      abel
  have hsum : (1 - (T 1 : LaurentPolynomial ℤ)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), (T ((j : ℤ) - (i : ℤ)) : LaurentPolynomial ℤ)) =
      ∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - (i : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => htele i (parts i)
  have hrhs : (T M : LaurentPolynomial ℤ) * (1 - (1 - T 1) * (1 - T (-1)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) =
      T M - (1 - T (-1)) * (T M * (∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - (i : ℤ))))) := by
    have hcomm : (1 - (T 1 : LaurentPolynomial ℤ)) * (1 - T (-1)) *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) =
        (1 - T (-1)) * ((1 - T 1) * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) := by
      ring
    rw [hcomm, hsum]
    ring
  rw [hrhs]
  have hneg : -(T M * (∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - (i : ℤ))))) =
      ∑ i ∈ Finset.range N, ((T (M + (parts i : ℤ) - (i : ℤ)) : LaurentPolynomial ℤ) - T (M - (i : ℤ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, ← T_add, ← T_add, neg_sub]
    congr 2 <;> ring
  rw [← hneg]
  ring
