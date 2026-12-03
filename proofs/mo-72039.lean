import OMAStatements.S_mo_72039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  set w := z - (1 - u) / t with hwdef
  have hw : w ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at h
    exact ht h
  have h1 : t * w = -1 := by
    rw [h, neg_mul, inv_mul_cancel₀ hw]
  have h3 : t * w = t * z - (1 - u) := by
    rw [hwdef, mul_sub, mul_div_cancel₀ _ ht]
  have h2 : t * z = -u := by
    rw [h3] at h1
    linear_combination h1
  rw [eq_div_iff hz]
  linear_combination t * h2
