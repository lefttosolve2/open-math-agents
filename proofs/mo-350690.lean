import OMAStatements.S_mo_350690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x hx
  have hd := (hasDerivAt_pow n x).unique hx
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : x ^ (n - 1) = 0 := (mul_eq_zero.mp hd).resolve_left hn0
  have hx0 : x = 0 := by
    by_contra h
    exact (pow_ne_zero (n - 1) h) hp
  simp [hx0, show n ≠ 0 by omega]
