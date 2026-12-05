import OMAStatements.S_mo_241877
import Mathlib

open OMA.S_mo_241877 in
theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp [coneD, hd, map_add, map_neg]
  · ext <;> simp [coneD, coneH]
  · simp [coneD]
