import OMAStatements.S_mse_979474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_979474.main := by
  intro R _ h x y
  have h1 : ∀ a b : R, a * b * a = a * a * b := by
    intro a b
    have e1 := h a (b + 1)
    have e2 := h a b
    have key : a * b * a - a * a * b = ((a * (b + 1)) ^ 2 - a ^ 2 * (b + 1) ^ 2) - ((a * b) ^ 2 - a ^ 2 * b ^ 2) := by
      noncomm_ring
    rw [e1, e2, sub_self, sub_self, sub_zero] at key
    exact sub_eq_zero.mp key
  have e := h1 (x + 1) y
  have key : y * x - x * y = ((x + 1) * y * (x + 1) - (x + 1) * (x + 1) * y) - (x * y * x - x * x * y) := by
    noncomm_ring
  rw [e, h1 x y, sub_self, sub_self, sub_zero] at key
  exact (sub_eq_zero.mp key).symm
