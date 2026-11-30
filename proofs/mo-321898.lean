import OMAStatements.S_mo_321898
import Mathlib

open OMA.S_mo_321898 in
theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro X op _ hsd _
  funext q
  obtain ⟨a, b, c⟩ := q
  simp only [Function.comp_apply, T1, oneT, T]
  rw [hsd a b c]
