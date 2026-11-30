import OMAStatements.S_arxiv_2411_17144

open scoped BigOperators
open LaurentPolynomial

namespace OMA.S_arxiv_2411_17144

private lemma telescope_T (m : ℕ) (i : ℕ) :
    (1 - (T 1 : LaurentPolynomial ℤ)) *
      (∑ j ∈ Finset.range m, (T ((j : ℤ) - i) : LaurentPolynomial ℤ)) =
    T (-(i : ℤ)) - T ((m : ℤ) - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hmul : (1 - (T 1 : LaurentPolynomial ℤ)) * T ((m : ℤ) - i) =
        T ((m : ℤ) - i) - T (((m + 1 : ℕ) : ℤ) - i) := by
      rw [sub_mul, one_mul, ← T_add]
      congr 2
      push_cast
      ring
    rw [hmul]
    ring

end OMA.S_arxiv_2411_17144

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have hsum : (1 - (T 1 : LaurentPolynomial ℤ)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), (T ((j : ℤ) - i) : LaurentPolynomial ℤ)) =
      ∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact OMA.S_arxiv_2411_17144.telescope_T (parts i) i
  have hmulM : (T M : LaurentPolynomial ℤ) *
      (∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - i))) =
      -(∑ i ∈ Finset.range N, ((T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ) - T (M - i))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_sub, ← T_add, ← T_add]
    have h1 : M + -(i : ℤ) = M - i := by ring
    have h2 : M + ((parts i : ℤ) - i) = M + (parts i : ℤ) - i := by ring
    rw [h1, h2]
    ring
  calc
    (T M : LaurentPolynomial ℤ) + (1 - T (-1)) *
        (∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i)))
      = T M - (1 - T (-1)) *
        (T M * (∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - i)))) := by
        rw [hmulM]; ring
    _ = T M * (1 - (1 - T 1) * (1 - T (-1)) *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) := by
        rw [← hsum]; ring
