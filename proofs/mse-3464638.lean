import OMAStatements.S_mse_3464638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3464638.main := by
  have h0 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h0
  have hz : (1 : ℝ) / (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hz, sub_zero] at h0
  rw [h0.tsum_eq]
  have hpi := Real.pi_gt_d2
  have h5 : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith
