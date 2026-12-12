import OMAStatements.S_mse_1592062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1592062.main := by
  intro p q m k hpq hp hq
  have hm : m = p + q := by
    have h : (p - q) * (m - (p + q)) = 0 := by linear_combination hq - hp
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hpq
    · linarith
  rw [hm] at hp
  linear_combination (-1 : ℝ) * hp
