import OMAStatements.S_mo_72039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz H
  set w := z - (1 - u) / t with hwdef
  have hw : w ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at H
    exact ht H
  have e : t * w = -1 := by rw [H, neg_mul, inv_mul_cancel₀ hw]
  have e2 : t * w = t * z - (1 - u) := by rw [hwdef]; field_simp
  have h : t * z = -u := by linear_combination e2.symm.trans e + (0:ℂ)
  rw [eq_div_iff hz]
  linear_combination t * h
