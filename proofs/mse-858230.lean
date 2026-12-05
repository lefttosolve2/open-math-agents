import OMAStatements.S_mse_858230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_858230.main := by
  intro x h0 h1
  refine ⟨?_, Real.sin_le h0⟩
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · have hpi : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩
    have ht := Real.lt_tan hpos hpi
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 - x ^ 2 / 2 := by
      calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt ((1 - x ^ 2 / 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x ^ 2)])
        _ = 1 - x ^ 2 / 2 := Real.sqrt_sq (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hsq hpos.le, mul_le_mul_of_nonneg_left hcos hpos.le]
