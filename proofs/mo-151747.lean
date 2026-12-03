import OMAStatements.S_mo_151747
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c h0 h1 h2 h3
  have hb : b = c + 3 / 2 := by simp only [c]; ring
  clear_value c
  subst hb
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    Nat.cast_mul, Nat.cast_succ, add_zero, zero_add, one_mul, mul_one, pow_zero, pow_one]
  have e1 : c + 1 + 1 = c + 2 := by ring
  have e2 : c + 2 + 1 = c + 3 := by ring
  field_simp
  ring
