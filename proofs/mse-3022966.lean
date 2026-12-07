import OMAStatements.S_mse_3022966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3022966.main := by
  rintro a b ha hb ⟨x, hx, huniq⟩
  by_cases hab : a + b = 0
  · have hb' : b = -a := by linarith
    rw [hb', abs_neg]
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (a + b) = 2 * (a ^ 2 + b ^ 2) :=
      ⟨2 * (a ^ 2 + b ^ 2) / (a + b), div_mul_cancel₀ _ hab⟩
    have hy : a * ((c - x) - a) ^ 2 + b * ((c - x) - b) ^ 2 = 0 := by
      linear_combination hx + (c - 2 * x) * hc
    have e : c - x = x := huniq (c - x) hy
    have hS : x * (a + b) = a ^ 2 + b ^ 2 := by
      linear_combination (1 / 2 : ℝ) * hc - (1 / 2 : ℝ) * (a + b) * e
    have key : a * b * (a - b) ^ 2 = 0 := by
      linear_combination (a + b) * hx - (x * (a + b) - (a ^ 2 + b ^ 2)) * hS
    have hab' : a - b = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h (mul_ne_zero ha hb)
      · exact (pow_eq_zero_iff two_ne_zero).mp h
    rw [sub_eq_zero.mp hab']
