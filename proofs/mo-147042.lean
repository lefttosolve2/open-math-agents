-- Credit: @longvvy
import OMAStatements.S_mo_147042

theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simpa using this.symm
