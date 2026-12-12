import OMAStatements.S_mo_432251
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432251.main := by
  intro f z hinv h
  rw [← hinv, h]
  simp [OMA.S_mo_432251.dilog]
