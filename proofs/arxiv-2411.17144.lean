import OMAStatements.S_arxiv_2411_17144

open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have tel : ∀ (p : ℕ) (i : ℤ), (∑ j ∈ Finset.range p, (T ((j : ℤ) - i) : LaurentPolynomial ℤ)) *
      (1 - T 1) = T (-i) - T ((p : ℤ) - i) := by
    intro p i
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have e : (T ((p : ℤ) - i) : LaurentPolynomial ℤ) * T 1 = T (((p + 1 : ℕ) : ℤ) - i) := by
        rw [← T_add]; congr 1; push_cast; ring
      rw [mul_sub, mul_one, e]
      ring
  have hS : (1 - T 1) * (1 - T (-1)) * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i),
      (T ((j : ℤ) - i) : LaurentPolynomial ℤ)) =
      (1 - T (-1)) * ∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - i)) := by
    rw [Finset.sum_congr rfl (fun i _ => (tel (parts i) i).symm), ← Finset.sum_mul]
    ring
  have hM : (T M : LaurentPolynomial ℤ) * ∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - i)) =
      ∑ i ∈ Finset.range N, (T (M - i) - T (M + (parts i : ℤ) - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_sub, ← T_add, ← T_add]
    congr 2 <;> ring
  rw [hS]
  calc (T M : LaurentPolynomial ℤ) + (1 - T (-1)) *
        ∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i))
      = T M - (1 - T (-1)) * ∑ i ∈ Finset.range N, (T (M - i) - T (M + (parts i : ℤ) - i)) := by
        simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        ring
    _ = _ := by rw [← hM]; ring
