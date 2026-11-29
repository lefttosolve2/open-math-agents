import OMAStatements.S_oeis_a394511
import Mathlib

/-! Proof. For `n ≥ 6` the definition gives `a n = 2 * ((n + 21) / 5)`, and
`(n + 16) / 5 + 1 = (n + 21) / 5`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a394511.main := by
  intro n hn
  unfold OMA.S_oeis_a394511.a
  rw [if_neg (by omega), if_neg (by omega)]
  omega
