import OMAStatements.S_mo_72039
import Mathlib

open OMA.S_mo_72039

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hw : z - (1 - u) / t ≠ 0 := by
    intro h0; rw [h0, inv_zero, neg_zero] at h; exact ht h
  have e := congrArg (· * (z - (1 - u) / t)) h
  rw [neg_mul, inv_mul_cancel₀ hw] at e
  have e2 : t * z - (1 - u) = -1 := by rw [← e]; field_simp
  rw [eq_div_iff hz]
  linear_combination t * e2
