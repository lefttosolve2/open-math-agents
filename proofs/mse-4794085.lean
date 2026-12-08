import OMAStatements.S_mse_4794085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4794085.main := by
  have hg : Summable (fun n : ℕ => 14 / ((n : ℝ) + 1) ^ 3) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).mpr h1
    refine (h2.mul_left 14).congr (fun n => ?_)
    push_cast
    ring
  refine Summable.of_norm_bounded hg (fun n => ?_)
  rw [Real.norm_eq_abs]
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h
  · interval_cases n <;> norm_num [abs_div]
  · have hm : (4 : ℝ) ≤ n := by exact_mod_cast h
    have hx : (0 : ℝ) ≤ (n : ℝ) - 4 := by linarith
    have hpos : 0 < (n : ℝ) ^ 3 - 5 * n := by
      nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
    rw [abs_of_pos (one_div_pos.mpr hpos), div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
