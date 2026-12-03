import OMAStatements.S_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨{ toFun := fun a _ => a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    LinearMap.proj (0 : Fin (k + 1)), ?_⟩
  ext a
  rfl
