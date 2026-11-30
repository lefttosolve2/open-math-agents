import OMAStatements.S_mo_106892

theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor <;> intro h
  · exact ⟨lt_of_le_of_lt hab h, lt_of_lt_of_le (lt_of_le_of_lt hab h) hcd,
      h, lt_of_lt_of_le h hcd⟩
  · exact h.2.2.1