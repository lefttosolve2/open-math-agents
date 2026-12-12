import OMAStatements.S_mo_444233

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444233.main) := by
  intro h
  obtain ⟨u, v, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, he⟩ := h 1 1 one_pos one_pos (Nat.coprime_one_left 1)
  push_cast at hu1 hu2 hv1 hv2 he
  omega
