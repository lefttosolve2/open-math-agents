import OMAStatements.S_mo_238894
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_238894.transition] <;> linarith
  · intro i
    fin_cases i <;> simp [OMA.S_mo_238894.transition, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> simp [OMA.S_mo_238894.transition, Fin.sum_univ_two] <;> ring
  · simp [OMA.S_mo_238894.transition, Fin.sum_univ_two]
    ring
