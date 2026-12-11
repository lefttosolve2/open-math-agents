import OMAStatements.S_mo_232727

open OMA.S_mo_232727 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232727.main) := fun ⟨f, g, h⟩ => by
  have := h 1 1
  have := h 1 2
  norm_num [coeffs] at *
  linarith
