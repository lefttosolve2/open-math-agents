import OMAStatements.S_oeis_a164950
import Mathlib

/-!
OEIS A164950. For `n > 4` the definition is the indicator of `n % 6 ∈ {0, 4, 5}`, which is the
statement.
-/

open OMA.S_oeis_a164950 in
theorem OMA.solution : type_of% @OMA.S_oeis_a164950.main := by
  intro n hn
  unfold a
  rw [if_neg (by omega)]
  split_ifs with h
  · simp [h]
  · simp [h]
