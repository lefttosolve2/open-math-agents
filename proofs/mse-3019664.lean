import OMAStatements.S_mse_3019664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3019664.main := by
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (fun n => ?_) ?_ (fun n x hx => ?_)
  · exact ((continuous_pow (n + 1)).div_const _).continuousOn
  · have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using h
  · obtain ⟨h0, h1⟩ := hx
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hxn : x ^ (n + 1) ≤ 1 := pow_le_one₀ h0 h1
    have hxn0 : 0 ≤ x ^ (n + 1) := pow_nonneg h0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hxn0 hp.le), div_le_div_iff₀ hp hp]
    exact mul_le_mul_of_nonneg_right hxn hp.le
