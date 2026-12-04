import OMAStatements.S_mo_334438
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  exact ⟨{ toCategoryStruct := OMA.S_mo_334438.additiveCategoryStruct, id_comp := fun F => (by rfl), comp_id := fun F => (by rfl), assoc := fun F G H => (by rfl) }, rfl⟩
