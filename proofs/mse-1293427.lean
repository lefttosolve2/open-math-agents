import OMAStatements.S_mse_1293427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1293427.main := by
  intro n h0 h1
  have a : (n : ℚ) ≠ 0 := by exact_mod_cast h0
  have hn1 : (n : ℚ) ≠ -1 := by exact_mod_cast h1
  have b : (n : ℚ) + 1 ≠ 0 := by
    intro h
    apply hn1
    linarith
  field_simp
