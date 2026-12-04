import OMAStatements.S_mo_421938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  intro k
  have hs : 0 < Real.sqrt (4 * Real.pi * t) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht)
  refine ⟨?_, ?_⟩
  · show (Real.exp (-(0 - y) ^ 2 / (4 * t)) - Real.exp (-(0 + y) ^ 2 / (4 * t)))
      / Real.sqrt (4 * Real.pi * t) = 0
    have h : (0 - y) ^ 2 = (0 + y) ^ 2 := by ring
    rw [h, sub_self, zero_div]
  · show 0 < (Real.exp (-(x - y) ^ 2 / (4 * t)) - Real.exp (-(x + y) ^ 2 / (4 * t)))
      / Real.sqrt (4 * Real.pi * t)
    apply div_pos _ hs
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have h4 : (0 : ℝ) < 4 * t := by linarith
    rw [div_lt_div_iff_of_pos_right h4]
    nlinarith [mul_pos hx hy]
