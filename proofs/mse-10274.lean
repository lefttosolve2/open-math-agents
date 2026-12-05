import OMAStatements.S_mse_10274
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_10274.main := by
  intro R _ h a b
  have h2 : ∀ x : R, x + x = 0 := fun x => by
    have e := h (x + x)
    have e1 : (x + x) * (x + x) = x * x + x * x + x * x + x * x := by noncomm_ring
    rw [e1, h x] at e
    have e2 : (x + x) + (x + x) = (x + x) + 0 := by
      calc (x + x) + (x + x) = x + x + x + x := by abel
        _ = x + x := e
        _ = (x + x) + 0 := (add_zero _).symm
    exact add_left_cancel e2
  have e := h (a + b)
  have e1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by noncomm_ring
  rw [e1, h a, h b] at e
  have e3 : a + (a * b + b * a) + b = a + 0 + b := by
    calc a + (a * b + b * a) + b = a + a * b + b * a + b := by abel
      _ = a + b := e
      _ = a + 0 + b := by rw [add_zero]
  have e4 : a * b + b * a = 0 := add_left_cancel (add_right_cancel e3)
  calc a * b = -(b * a) := eq_neg_of_add_eq_zero_left e4
    _ = b * a := neg_eq_of_add_eq_zero_right (h2 (b * a))
