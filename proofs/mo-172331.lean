import OMAStatements.S_mo_172331

open OMA.S_mo_172331

theorem OMA.solution : type_of% @OMA.S_mo_172331.main := by
  intro D M A R xs
  change ¬ (∀ M' : LModel D, ¬ M'.rel R (fun i => A (xs i)))
  intro h
  exact h ⟨fun _ _ => True⟩ True.intro
