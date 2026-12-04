import OMAStatements.S_mo_353150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  have r3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.row = 1 := by decide +kernel
  have r12 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.row = 1 := by decide +kernel
  have r111 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.row = 1 := by decide +kernel
  have h3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.hook = 1 := by decide +kernel
  have h12 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.hook = 2 := by decide +kernel
  have h111 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.hook = 2 := by decide +kernel
  have c3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.column = 1 := by decide +kernel
  have c12 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.column = 1 := by decide +kernel
  have c111 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.column = 1 := by decide +kernel
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
      r3, r12, r111]
    push_cast
    ring
  · simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
      h3, h12, h111]
    push_cast
    ring
  · simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
      c3, c12, c111]
    push_cast
    ring
