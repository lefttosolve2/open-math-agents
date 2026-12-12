import OMAStatements.S_mo_280908

open OMA.S_mo_280908


theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  unfold cr
  field_simp [hac, hbd, had, hbc]
