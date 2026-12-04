import OMAStatements.S_mo_457329
import Mathlib

-- Associativity by ring. The difference is (t - u) * x * y, of absolute value at most
-- |t - u| when |x|, |y| <= 1.

open OMA.S_mo_457329 in
theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨by unfold op; ring, fun hx hy => ?_⟩
  have h : op t x y - op u x y = (t - u) * (x * y) := by unfold op; ring
  rw [h, abs_mul, abs_mul]
  have h1 : |x| * |y| ≤ 1 := by
    calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
      _ = 1 := one_mul 1
  calc |t - u| * (|x| * |y|) ≤ |t - u| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |t - u| := mul_one _
