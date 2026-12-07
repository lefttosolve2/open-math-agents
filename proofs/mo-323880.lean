import OMAStatements.S_mo_323880

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := fun u p q f rho E h hp hq hf => by
  simp [← hq, ← hf, (h _).1, (h _).2, funext hp]
