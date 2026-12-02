import OMAStatements.S_mo_189061

-- The zero polynomial vanishes at 0 and has the right root 1, but 0 + C 1 has no root at all.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189061.main) := fun h =>
  (h 0 (by simp) ⟨1, by simp, by simp⟩ 1).elim (by simp)
