import OMAStatements.S_mse_4303501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4303501.main := by
  intro x
  rcases le_or_gt x 0 with h | h
  · exact lt_of_le_of_lt h (Real.rpow_pos_of_pos (by norm_num) x)
  · have h1 : (2 : ℝ) ^ ((⌊x⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le h.le)
    rw [Real.rpow_natCast] at h1
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) ⌊x⌋₊
    norm_num at h2
    linarith [Nat.lt_floor_add_one x]
