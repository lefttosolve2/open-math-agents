import OMAStatements.S_arxiv_2411_17144

open Finset LaurentPolynomial

namespace OMA.X_arxiv_2411_17144

private theorem telescoping (a : ℤ) (n : ℕ) :
    (1 - (T 1 : LaurentPolynomial ℤ)) * (∑ j ∈ range n, T ((j : ℤ)+a)) =
      T a - T ((n : ℤ)+a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,sub_mul,one_mul,← T_add,Nat.cast_succ]
    rw [show (1:ℤ) + ((n:ℤ)+a) = (n:ℤ)+1+a by ring]
    abel

end OMA.X_arxiv_2411_17144

open OMA.X_arxiv_2411_17144

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  let A : LaurentPolynomial ℤ := T M
  let B : LaurentPolynomial ℤ := 1-T (-1)
  let C : LaurentPolynomial ℤ := 1-T 1
  let D (i : ℕ) : LaurentPolynomial ℤ := ∑ j ∈ range (parts i), T ((j:ℤ)-i)
  have he (i : ℕ) :
      T (M+(parts i:ℤ)-i) - T (M-i) = -(A*(C*D i)) := by
    have ht := telescoping (-(i:ℤ)) (parts i)
    change C * D i = T (-(i:ℤ)) - T ((parts i:ℤ)+ -(i:ℤ)) at ht
    rw [ht,mul_sub,← T_add,← T_add]
    simp only [sub_eq_add_neg]
    rw [add_assoc M (parts i : ℤ)]
    abel
  change A+B*(∑ i ∈ range N,(T (M+(parts i:ℤ)-i)-T (M-i))) =
    A*(1-C*B*(∑ i ∈ range N, D i))
  simp_rw [he, sum_neg_distrib, ← mul_sum]
  ring
