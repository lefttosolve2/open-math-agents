import OMAStatements.S_oeis_a289072

open OMA.S_oeis_a289072

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289072.main) := by
  intro h
  have bad := (h.2 1 le_rfl).2
  norm_num [a, show W 0 = 0 by decide] at bad
