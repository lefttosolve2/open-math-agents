import OMAStatements.S_mo_455218
import Mathlib

-- For n = 1, 2, 3 the first 2^(n+1) bits of the 30-bit example prefix contain
-- every n-bit word as a contiguous subword. Only n ≤ 3 matters, so split on
-- n and let the kernel check each case.

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n h1 h2
  interval_cases n <;> decide
