import OMAStatements.S_mse_776931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_776931.main := by
  intro x y z hx hy hz h
  have e : x * y * z * ((x + y + z) ^ 3 - 54 * x * y * z) = 2 * ((x - y) * (y - z) * (z - x)) ^ 2 := by
    linear_combination (-(2 * (x * y + y * z + z * x) ^ 2 - 9 * (x + y + z) * (x * y * z))) * h
  have hprod : 0 ≤ x * y * z * ((x + y + z) ^ 3 - 54 * x * y * z) := by
    rw [e]; positivity
  have h54 : 0 ≤ (x + y + z) ^ 3 - 54 * x * y * z := by
    by_contra hc
    push_neg at hc
    have : x * y * z * ((x + y + z) ^ 3 - 54 * x * y * z) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hc
    linarith
  have key : 2 * x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
    have : ((x + y + z) / 3) ^ 3 = (x + y + z) ^ 3 / 27 := by ring
    rw [this]
    linarith
  have hs : 0 ≤ (x + y + z) / 3 := by positivity
  calc (2 * x * y * z) ^ ((1 : ℝ) / 3) ≤ (((x + y + z) / 3) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) key (by norm_num)
    _ = (x + y + z) / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
        norm_num
