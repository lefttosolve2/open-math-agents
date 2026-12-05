import OMAStatements.S_mo_450112

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := by
  unfold OMA.S_mo_450112.approximation
  open Polynomial in
  exact ⟨-35 + 110*X^4 - 405*X^8 + 851*X^12 - 2025*X^16 + 2750*X^20 - 4375*X^24 + 3125*X^28 - 3125*X^32, by ring⟩
