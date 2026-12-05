import OMAStatements.S_mo_334438
import Mathlib

open CategoryTheory OMA.S_mo_334438

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  refine ⟨{ toCategoryStruct := additiveCategoryStruct, id_comp := ?_, comp_id := ?_, assoc := ?_ }, rfl⟩
  all_goals intros; rfl
