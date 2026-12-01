import OMAStatements.S_oeis_a143105
import Mathlib

-- The listed terms are given as an explicit 55-element list; the range n < 54 stops just short
-- of the last entry (48), so every value in range is odd. A closed computation, 54 cases.
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143105.main := fun n hn => by
  interval_cases n <;> decide
