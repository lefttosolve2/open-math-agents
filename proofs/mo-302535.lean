import OMAStatements.S_mo_302535

open Finset MvPolynomial OMA.S_mo_302535

lemma tableau_coeff_formula (n : ℕ) (p : Equiv.Perm (Fin 4)) :
    coeff (target n) (monomial (staircase p) 1 * schur ^ (2 * n)) =
      OMA.S_mo_302535.count n p := by
  classical
  unfold OMA.S_mo_302535.count schur
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hc (j : ℕ) : (j : MvPolynomial (Fin 4) ℕ) = C j :=
    (map_natCast (C : ℕ →+* MvPolynomial (Fin 4) ℕ) j).symm
  rw [hc (Nat.multinomial univ k)]
  simp only [MvPolynomial.monomial_pow, one_pow]
  rw [← MvPolynomial.monomial_sum_index univ (fun t => k t • weight t)
    (Nat.multinomial univ k), MvPolynomial.monomial_mul, one_mul,
    MvPolynomial.coeff_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_302535.main := by
  intro n
  unfold degree
  simp only [tableau_coeff_formula]
