import OMAStatements.S_oeis_a369686
import Mathlib.Tactic

open OMA.S_oeis_a369686

/-- The OEIS entry's list of A369686 has 13 at position 31, so the first index where
the prime 13 enters the LCM is 31.  The sequence is a literal list, so this is a
finite computation. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a369686.main := by
  decide
