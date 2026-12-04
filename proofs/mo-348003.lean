import OMAStatements.S_mo_348003
import Mathlib

-- sqrt 1 = 1 gives -2/8 = -1/4; and every term of the series has a factor 0^(n+1) = 0.

theorem OMA.solution : type_of% @OMA.S_mo_348003.main := by
  constructor
  · have h : (1 - 14 * 0 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [h, Real.sqrt_one]
    norm_num
  · intro m
    have h : (fun n : ℕ => m (n + 1) * (0 : ℝ) ^ (n + 1)) = fun _ => 0 := by
      funext n
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
    rw [h, tsum_zero]
