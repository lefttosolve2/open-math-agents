import OMAStatements.S_mse_1331461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1331461.main := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 3)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := mul_pos (pow_pos hn' 2) (by positivity)
  rw [div_le_iff₀ hd]
  have e : 3 * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) = 3 * ((n : ℝ) + 1) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e]
  nlinarith
