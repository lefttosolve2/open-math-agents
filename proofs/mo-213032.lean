import OMAStatements.S_mo_213032

open OMA.S_mo_213032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_213032.main) := by
  intro h
  have h2 := (h 3 2 0 (⊤ : SimpleGraph (Fin 3)) (by decide) (by decide) ⟨0, 1, by decide⟩
    (by simp) 0).2.1
  revert h2
  decide
