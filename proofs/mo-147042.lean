import OMAStatements.S_mo_147042

open OMA.S_mo_147042


theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  simpa using (Finset.sum_pow_eq_sum_piAntidiag (s := (Finset.univ : Finset (Fin s))) (f := fun _ => (1 : ℕ)) n).symm
