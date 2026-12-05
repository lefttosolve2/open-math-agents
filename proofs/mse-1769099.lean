import OMAStatements.S_mse_1769099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1769099.main := by
  intro a b hab ha hb
  have hc : 0 < Real.sqrt (Real.sqrt 2 + 1) := Real.sqrt_pos.2 (by positivity)
  set c := Real.sqrt (Real.sqrt 2 + 1) with hcdef
  have hc0 : c ≠ 0 := hc.ne'
  have hs : a + b = 2 * c := by
    have e : (a - b) * (a + b) = (a - b) * (2 * c) := by linear_combination ha - hb
    exact mul_left_cancel₀ (sub_ne_zero.2 hab) e
  have hp : a * b = c := by linear_combination (-1 : ℝ) * ha + a * hs
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp
    exact hc0 hp.symm
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp
    exact hc0 hp.symm
  have key : a ^ 3 + b ^ 3 = 8 * c ^ 3 - 6 * c ^ 2 := by
    have e : a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by ring
    rw [e, hs, hp]
    ring
  have key2 : (a * b) ^ 3 = c ^ 3 := by rw [hp]
  calc 1 / a ^ 3 + 1 / b ^ 3 = (a ^ 3 + b ^ 3) / (a * b) ^ 3 := by
        rw [div_add_div _ _ (pow_ne_zero 3 ha0) (pow_ne_zero 3 hb0)]
        ring
    _ = (8 * c ^ 3 - 6 * c ^ 2) / c ^ 3 := by rw [key, key2]
    _ = 8 - 6 / c := by
        rw [eq_sub_iff_add_eq, div_add_div _ _ (pow_ne_zero 3 hc0) hc0, div_eq_iff (mul_ne_zero (pow_ne_zero 3 hc0) hc0)]
        ring
