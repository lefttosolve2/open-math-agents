import OMAStatements.S_mse_1465179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1465179.main := by
  intro n
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_iff₀ (by positivity)]
  have hs := Real.abs_sin_le_one ((n : ℝ) ^ 2)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    linarith
