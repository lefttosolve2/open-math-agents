import OMAStatements.S_oeis_a271673
import Mathlib

open OMA.S_oeis_a271673

theorem OMA.solution : type_of% @OMA.S_oeis_a271673.main := by
  intro n
  first | exact Nat.zero_le _ | positivity | decide
