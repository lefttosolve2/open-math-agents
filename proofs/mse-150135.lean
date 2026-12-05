import OMAStatements.S_mse_150135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_150135.main := by
  intro p
  refine ⟨2 ^ p, fun a b ha hb => ?_⟩
  have hm : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (by positivity) hm p
  have h2 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases max_choice a b with h | h <;> rw [h]
    · have := pow_pos hb p
      linarith
    · have := pow_pos ha p
      linarith
  rw [mul_pow] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  linarith
