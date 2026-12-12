import OMAStatements.S_mse_2049561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2049561.main := by
  intro a b ha hab x y n hx hy hn
  subst hn
  have hb : 0 < b := ha.trans hab
  rw [pow_add, pow_add]
  exact ⟨mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.le hy.ne') (pow_pos ha x),
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hab ha.le hx.ne') (pow_pos hb y)⟩
