import OMAStatements.S_oeis_a233331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a233331.main := by
  constructor
  · intro n
    simp
  · intro n
    exact_mod_cast (Nat.zero_le (OMA.S_oeis_a233331.a n))
