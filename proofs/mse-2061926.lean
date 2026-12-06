import OMAStatements.S_mse_2061926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2061926.main := by
  intro R _ h x
  have h2 := h (2 * x)
  have e : (2 * x) ^ 3 = 8 * x ^ 3 := by
    rw [(Commute.ofNat_left 2 x).mul_pow]
    norm_num
  rw [e, h x] at h2
  have h6 : (6 : R) * x = 8 * x - 2 * x := by
    rw [← sub_mul]
    norm_num
  rw [h6, h2, sub_self]
