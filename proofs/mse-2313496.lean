import OMAStatements.S_mse_2313496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2313496.main := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (Real.log_natCast_nonneg n) (by positivity)) (fun n => ?_)
    ((Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_rpow_div hn'.le (by norm_num : (0 : ℝ) < 1 / 2)
  have h32 : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn' _
  have h12 : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn' _
  have hsplit : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hn', show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
  rw [div_le_iff₀ (by positivity), hsplit]
  calc Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
    _ = 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      field_simp
