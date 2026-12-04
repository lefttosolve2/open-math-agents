import OMAStatements.S_mo_241877
open OMA.S_mo_241877

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M inst d hd
  constructor
  · rintro ⟨a,b⟩; ext <;> simp [coneD, map_add, hd]
  constructor
  · rintro ⟨a,b⟩; ext <;> simp [coneD, coneH] <;> abel
  · intro x; ext <;> simp [coneD]