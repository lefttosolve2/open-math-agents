import OMAStatements.S_mse_2853054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2853054.main := by
  intro a b k x y ha hb hk h1 h2 hx hy
  subst hx hy
  rw [one_div_div, one_div_div, ← add_div, div_add_div _ _ ha hb,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero ha hb) hk) (mul_ne_zero ha hb)]
  ring
