import OMAStatements.S_mse_748074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_748074.main := by
  intro a ha hs
  apply Summable.mul_left
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hs.tendsto_atTop_zero (Iic_mem_nhds one_pos)] with n hn
  simp only [Set.mem_preimage, Set.mem_Iic] at hn
  have h0 := ha n
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos h0 3)]
  have h2 : a n * a n ≤ 1 := by nlinarith
  nlinarith
