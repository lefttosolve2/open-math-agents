import OMAStatements.S_mse_1212473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1212473.main := by
  intro b hb hdiv hs
  apply hdiv
  have ht := hs.tendsto_atTop_zero
  have hev : ∀ᶠ n in Filter.atTop, b n / (1 + b n) < 1 / 2 := ht (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine Summable.of_norm_bounded_eventually (hs.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  show ‖b n‖ ≤ 2 * (b n / (1 + b n))
  have hpos := hb n
  have h1 : 0 < 1 + b n := by linarith
  rw [div_lt_iff₀ h1] at hn
  rw [Real.norm_eq_abs, abs_of_pos hpos, mul_div_assoc', le_div_iff₀ h1]
  nlinarith
