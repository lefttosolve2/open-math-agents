import OMAStatements.S_arxiv_2411_17144

namespace OMA.P_arxiv_2411_17144

open OMA.S_arxiv_2411_17144 LaurentPolynomial

private lemma telescope_T (k : ℕ) (i : ℤ) :
    (1 - T (1 : ℤ) : LaurentPolynomial ℤ) * (∑ j ∈ Finset.range k, T ((j : ℤ) - i)) =
      T (-i) - T ((k : ℤ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hmul : (1 - T (1 : ℤ) : LaurentPolynomial ℤ) * T ((k : ℤ) - i) =
        T ((k : ℤ) - i) - T (((k + 1 : ℕ) : ℤ) - i) := by
      rw [sub_mul, one_mul, ← T_add]
      congr 2
      push_cast
      ring
    rw [hmul]
    ring

theorem solution : ∀ (M : ℤ) (parts : ℕ → ℕ) (N : ℕ),
    Antitone parts → (∀ i ≥ N, parts i = 0) →
    (T M : LaurentPolynomial ℤ) + (1 - T (-1)) *
      (∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i))) =
    T M * (1 - (1 - T 1) * (1 - T (-1)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) := by
  intro M parts N _ _
  have hsum :
      (1 - T (1 : ℤ) : LaurentPolynomial ℤ) *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) =
      ∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - (i : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => telescope_T (parts i) (i : ℤ)
  have hshift :
      (T M : LaurentPolynomial ℤ) *
        (∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - (i : ℤ)))) =
      -(∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - (i : ℤ)) - T (M - (i : ℤ)))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, ← T_add, ← T_add]
    have h1 : M + -(i : ℤ) = M - (i : ℤ) := by ring
    have h2 : M + ((parts i : ℤ) - (i : ℤ)) = M + (parts i : ℤ) - (i : ℤ) := by ring
    rw [h1, h2]
    ring
  symm
  calc
    (T M : LaurentPolynomial ℤ) * (1 - (1 - T 1) * (1 - T (-1)) *
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)))
        = T M - (1 - T (-1)) * (T M * ((1 - T 1) *
            (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)))) := by ring
    _ = T M - (1 - T (-1)) * (T M *
          (∑ i ∈ Finset.range N, (T (-(i : ℤ)) - T ((parts i : ℤ) - (i : ℤ))))) := by rw [hsum]
    _ = T M - (1 - T (-1)) *
          -(∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - (i : ℤ)) - T (M - (i : ℤ)))) := by rw [hshift]
    _ = T M + (1 - T (-1)) *
          (∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - (i : ℤ)) - T (M - (i : ℤ)))) := by ring

end OMA.P_arxiv_2411_17144

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := OMA.P_arxiv_2411_17144.solution
