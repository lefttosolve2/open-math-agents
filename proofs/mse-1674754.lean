import OMAStatements.S_mse_1674754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1674754.main := by
  intro p hp h2 a ha
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have e : (p - 1) / 2 = p / 2 := by omega
  rw [e]
  first
    | exact ZMod.pow_div_two_eq_neg_one_or_one p ha
    | exact ZMod.pow_div_two_eq_neg_one_or_one ha
