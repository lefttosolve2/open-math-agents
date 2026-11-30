import OMAStatements.S_mo_395961
import Mathlib.Tactic.Ring

-- Product rule: with g = -x f'' + f', g' = -x f''' and g'' = -f''' - x f'''', so
-- -x g'' + g' = x² f''''; and (-x f'')' - (-x f''') = -f''.

open Polynomial OMA.S_mo_395961 in
theorem OMA.solution : type_of% @OMA.S_mo_395961.main := by
  intro R _ p
  constructor
  · simp only [L, derivative_add, derivative_neg, derivative_mul, derivative_X, one_mul]
    ring
  · simp only [B, derivative_neg, derivative_mul, derivative_X, one_mul]
    ring
