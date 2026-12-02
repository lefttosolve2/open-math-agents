import OMAStatements.S_mo_461736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hc
  have h2 : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [div_pow, div_eq_iff (pow_ne_zero 2 h2)]
  constructor
  · intro h
    have e : (3 : K) * (x * (x ^ 3 + 4 * B)) * 4 = 0 := by
      have : (3 * x ^ 2) ^ 2 = 3 * x * (2 * y) ^ 2 := h
      rw [mul_pow (2 : K) y 2, hc] at this
      linear_combination (-4 : K) * this
    have h4 : (4 : K) ≠ 0 := by norm_num
    have h3 : (3 : K) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp e).resolve_right h4
    linear_combination this
  · intro h
    rw [mul_pow (2 : K) y 2, hc]
    linear_combination (-1 : K) * h
