import OMAStatements.S_mo_421938
import Mathlib

open OMA.S_mo_421938


theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht k
  simp only [k]
  refine ⟨by rw [show (0 - y)^2 = (0 + y)^2 by ring, sub_self, zero_div], ?_⟩
  refine div_pos ?_ (Real.sqrt_pos.mpr (mul_pos (mul_pos four_pos Real.pi_pos) ht))
  rw [sub_pos]
  apply Real.exp_lt_exp.mpr
  exact div_lt_div_of_pos_right (by nlinarith [mul_pos hx hy]) (mul_pos four_pos ht)
