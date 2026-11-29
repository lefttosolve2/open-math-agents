import OMAStatements.S_mo_428466

open OMA.S_mo_428466

theorem OMA.solution : type_of% @OMA.S_mo_428466.main := by
  intro m n
  rw [← Fin.sum_univ_eq_sum_range (fun i => (Polynomial.X : Polynomial ℤ) ^ i) m,
    Finset.sum_pow_eq_sum_piAntidiag, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => (pow_mul (Polynomial.X : Polynomial ℤ) (i : ℕ) (k i)).symm
