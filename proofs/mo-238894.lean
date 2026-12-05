import OMAStatements.S_mo_238894

namespace OMA.P_mo_238894

open OMA.S_mo_238894
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold transition
    split_ifs <;> linarith
  · intro i
    fin_cases i <;> simp [transition, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> simp [transition, Fin.sum_univ_two] <;> ring
  · simp [transition, Fin.sum_univ_two]
    ring

end OMA.P_mo_238894

theorem OMA.solution : type_of% @OMA.S_mo_238894.main :=
  OMA.P_mo_238894.solution
