import OMAStatements.S_mse_1125818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1125818.main := by
  have e7 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  have e8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [e7, e8]
  have hx7 : ((5040 : ℝ) ^ ((1 : ℝ) / 7)) ^ 7 = 5040 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hy8 : ((40320 : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = 40320 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 7 = 5040 → y ^ 8 = 40320 → x < y := by
    intro x y hx hy h7 h8
    by_contra hxy
    push_neg at hxy
    have h56 : y ^ 56 ≤ x ^ 56 := by
      first | exact pow_le_pow_left₀ hy hxy 56 | exact pow_le_pow_left hy hxy 56
    have e1 : x ^ 56 = (x ^ 7) ^ 8 := by ring
    have e2 : y ^ 56 = (y ^ 8) ^ 7 := by ring
    rw [e1, e2, h7, h8] at h56
    norm_num at h56
  exact key _ _ (by positivity) (by positivity) hx7 hy8
