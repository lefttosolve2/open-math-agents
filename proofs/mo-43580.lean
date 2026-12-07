import OMAStatements.S_mo_43580

-- Problem: MO 43580 (divisor sum of the von Mangoldt function is the logarithm)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_43580.main := by
  intro n
  exact ArithmeticFunction.vonMangoldt_sum

-- (touch)
