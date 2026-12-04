import OMAStatements.S_mo_265780
import Mathlib

-- The antidiagonal of divisor pairs is the image of the divisors under d -> (d, n/d)
-- (Nat.map_div_right_divisors), an embedding, so the cardinalities agree.

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n _
  rw [← Nat.map_div_right_divisors, Finset.card_map]
