import OMAStatements.S_mo_346440

open OMA.S_mo_346440 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346440.main) := fun h => h 1 le_rfl (by rw [Matrix.det_unique]; simp [x])
