import OMAStatements.S_mo_72039
import Mathlib

/-!
Write w = z - (1-u)/t. If w = 0 then t = 0, impossible; so t * w = -1, which gives
t * z + u = 0, and then t^2 * z = -(t * u).
-/

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hw : z - (1 - u) / t ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at h
    exact ht h
  have h1 : t * (z - (1 - u) / t) = -1 := by
    linear_combination (z - (1 - u) / t) * h - mul_inv_cancel₀ hw
  rw [eq_div_iff hz]
  linear_combination t * (h1 + (1 - u) * mul_inv_cancel₀ ht)
