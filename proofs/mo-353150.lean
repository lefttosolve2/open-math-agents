import OMAStatements.S_mo_353150
import Mathlib

open OMA.S_mo_353150 in
theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  have h1 : tableaux [3] row = 1 := by decide +kernel
  have h2 : tableaux [1,2] row = 1 := by decide +kernel
  have h3 : tableaux [1,1,1] row = 1 := by decide +kernel
  have h4 : tableaux [3] hook = 1 := by decide +kernel
  have h5 : tableaux [1,2] hook = 2 := by decide +kernel
  have h6 : tableaux [1,1,1] hook = 2 := by decide +kernel
  have h7 : tableaux [3] column = 1 := by decide +kernel
  have h8 : tableaux [1,2] column = 1 := by decide +kernel
  have h9 : tableaux [1,1,1] column = 1 := by decide +kernel
  intro x y z
  simp only [expand, schur3, schur21, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  push_cast
  refine ⟨by ring, by ring, by ring⟩
