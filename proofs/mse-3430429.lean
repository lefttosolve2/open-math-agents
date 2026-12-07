import OMAStatements.S_mse_3430429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3430429.main := by
  intro x h0 h1
  rcases h0.eq_or_lt with h | h
  · subst h
    simp only [mul_zero, zero_mul]
    exact tendsto_const_nhds
  · have hr0 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hr1 : 1 - x ^ 2 < 1 := by nlinarith
    have hl := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).mul_const x
    rw [zero_mul] at hl
    refine hl.congr (fun n => ?_)
    ring
