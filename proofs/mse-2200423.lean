import OMAStatements.S_mse_2200423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2200423.main := by
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  have h1 : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k ^ 2 + 2 * k := by
    rw [show (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have h2 : ((2 * k + 1) ^ 2 + 1) / 2 = 2 * k ^ 2 + 2 * k + 1 := by
    rw [show (2 * k + 1) ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [h1, h2]
  refine ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨2 * k + 1, -2, by ring⟩,
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-(2 * k + 1), 2, by ring⟩,
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-1, 1, by ring⟩⟩
