import OMAStatements.S_mo_259824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  have hcomm : ∀ x y : Equiv.Perm (Fin 2), x * y = y * x := by decide
  have hnil : Group.IsNilpotent (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
    letI : CommGroup (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
      { (inferInstance : Group (⊤ : Subgroup (Equiv.Perm (Fin 2)))) with
        mul_comm := fun ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext (hcomm x y) }
    infer_instance
  have htrans : ∀ a b : Fin 2, ∃ g ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))), g a = b := by
    intro a b
    exact ⟨Equiv.swap a b, Subgroup.mem_top _, Equiv.swap_apply_left a b⟩
  have hns := h 2 ⊤ htrans hnil (Equiv.swap (0 : Fin 2) 1) (Subgroup.mem_top _)
  exact hns ⟨0, 1, by decide, rfl⟩
