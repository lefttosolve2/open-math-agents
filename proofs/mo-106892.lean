import OMAStatements.S_mo_106892

open OMA.S_mo_106892

theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor
  · intro hbc
    exact ⟨lt_of_le_of_lt hab hbc,
      lt_of_le_of_lt hab (lt_of_lt_of_le hbc hcd),
      hbc, lt_of_lt_of_le hbc hcd⟩
  · intro h
    exact h.2.2.1
