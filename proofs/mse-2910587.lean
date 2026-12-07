import OMAStatements.S_mse_2910587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2910587.main := by
  intro x
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) n)
    (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (by exact_mod_cast Nat.factorial_le (by omega))
