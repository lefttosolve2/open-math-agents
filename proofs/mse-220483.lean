import OMAStatements.S_mse_220483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_220483.main := by
  rintro ⟨x, y, _, hy, h⟩
  have h5 : Irrational (√(5 : ℝ)) := by simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have hR : ((x ^ 2 + x * y - y ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h
  push_cast at hR
  have key : ((2 * (x : ℝ) + y) ^ 2) = 5 * (y : ℝ) ^ 2 := by linear_combination 4 * hR
  have hyR : |(y : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hy)
  have e : √(5 : ℝ) = |2 * (x : ℝ) + y| / |(y : ℝ)| := by
    rw [eq_div_iff hyR, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, key, Real.sqrt_mul (by norm_num)]
  apply h5.ne_rational |2 * x + y| |y|
  rw [e]
  simp [Int.cast_abs]
