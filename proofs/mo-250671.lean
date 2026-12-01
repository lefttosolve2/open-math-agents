import OMAStatements.S_mo_250671

-- Integer quadratic discriminants are 0 or 1 modulo four.
theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have h (z : ZMod 4) : z ^ 2 = 0 ∨ z ^ 2 = 1 := by
    fin_cases z <;> decide
  have hr : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    simp [h4]
  simpa only [hr] using h (b : ZMod 4)

