import OMAStatements.S_mo_426988

open OMA.S_mo_426988

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hprime hcover assignment
  constructor
  · rintro ⟨row, hrow, hholds⟩
    exact (hprime row hrow).2.1 assignment hholds
  · rintro ⟨column, hcolumn, hholds⟩
    obtain ⟨row, hrow, hsubset⟩ := hcover column hcolumn
    refine ⟨row, hrow, ?_⟩
    intro lit hlit
    exact hholds lit (hsubset hlit)
