import OMAStatements.S_mse_1565487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1565487.main := by
  intro x
  have h8 : x ^ 8 ≡ (x % 13) ^ 8 [ZMOD 13] := ((Int.mod_modEq x 13).pow 8).symm
  have h0 : 0 ≤ x % 13 := Int.emod_nonneg x (by norm_num)
  have h1 : x % 13 < 13 := Int.emod_lt_of_pos x (by norm_num)
  constructor
  · intro h
    have h' := h8.symm.trans h
    generalize x % 13 = r at h' h0 h1 ⊢
    interval_cases r <;> revert h' <;> decide
  · intro h
    refine h8.trans ?_
    rcases h with h | h | h | h <;> rw [h] <;> decide
