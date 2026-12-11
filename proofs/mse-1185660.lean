import OMAStatements.S_mse_1185660
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1185660.main := by
  refine ⟨Real.exp 1, ?_⟩
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := by gcongr
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn0]
