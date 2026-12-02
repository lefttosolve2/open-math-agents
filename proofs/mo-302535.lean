import OMAStatements.S_mo_302535

/-!
Expand `s_{(2,2)}^{2n} = (∑_T x^{w(T)})^{2n}` by the multinomial theorem:
`∑_k multinomial(k) x^{∑ k_T w(T)}` over `k` with `∑ k_T = 2n`. Multiplying by `x^{stair(p)}` and
taking the coefficient of `x^{target}` keeps exactly the `k` with
`stair(p) + ∑ k_T w(T) = target`, which is `count n p`.
-/

namespace OMA.P302535

open OMA.S_mo_302535 Finset MvPolynomial

theorem key (n : ℕ) (p : Equiv.Perm (Fin 4)) :
    coeff (target n) (monomial (staircase p) 1 * schur ^ (2 * n)) = count n p := by
  rw [schur, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, coeff_sum]
  unfold count
  apply sum_congr rfl
  intro k _
  have hprod : ∏ t ∈ (univ : Finset Tableau), (monomial (weight t) (1 : ℕ)) ^ (k t) =
      monomial (∑ t, k t • weight t) 1 := by
    rw [monomial_sum_one]
    apply prod_congr rfl
    intro t _
    rw [monomial_pow, one_pow]
  rw [hprod, show ((Nat.multinomial univ k : ℕ) : MvPolynomial (Fin 4) ℕ) =
      C (Nat.multinomial univ k) from (map_natCast C _).symm, C_mul_monomial, mul_one,
    monomial_mul, one_mul, coeff_monomial]

end OMA.P302535

open OMA.S_mo_302535 OMA.P302535 in
theorem OMA.solution : type_of% @OMA.S_mo_302535.main := by
  intro n
  unfold degree
  apply Finset.sum_congr rfl
  intro p _
  rw [key]
