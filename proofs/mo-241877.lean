import OMAStatements.S_mo_241877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · simp [OMA.S_mo_241877.coneD, map_add, hd]
    · simp [OMA.S_mo_241877.coneD, map_neg, hd]
  · rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH]
    · simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH]
  · intro x
    refine Prod.ext ?_ ?_
    · simp [OMA.S_mo_241877.coneD]
    · simp [OMA.S_mo_241877.coneD]
