import OMAStatements.S_mo_241877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [OMA.S_mo_241877.coneD, map_add, map_neg, hd, neg_neg]
    ext <;> simp
  · intro x
    simp only [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH, map_zero, zero_add]
    ext <;> simp
  · intro x
    simp [OMA.S_mo_241877.coneD]
