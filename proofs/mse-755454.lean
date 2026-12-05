import OMAStatements.S_mse_755454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_755454.main := by
  intro n
  have key : ((∑ i ∈ Finset.range 6, (n + i) ^ 2 : ℕ) : ZMod 12) = 7 := by
    push_cast [Finset.sum_range_succ]
    generalize (n : ZMod 12) = b
    revert b
    decide
  have h2 := (ZMod.natCast_eq_natCast_iff' (∑ i ∈ Finset.range 6, (n + i) ^ 2) 7 12).1 (by simpa using key)
  first
    | omega
    | simpa using h2
