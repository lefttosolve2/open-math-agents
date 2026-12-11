import OMAStatements.S_mo_408532
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := fun h =>
  let ⟨e, he, _⟩ := h PUnit (fun a => ⟨continuous_const, continuous_const⟩)
    (fun I _ _ => (Set.encard_le_one_iff_subsingleton.2 Set.subsingleton_of_subsingleton).trans (by norm_num))
  he (Subsingleton.elim _ _)
