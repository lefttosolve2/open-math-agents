import OMAStatements.S_oeis_a289002

open OMA.S_oeis_a289002

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289002.main) := by
  rintro ⟨m, _, _, h⟩
  have bad := (h 1 le_rfl).2
  norm_num [a, show W 0 = 0 by decide] at bad
