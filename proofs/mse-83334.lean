import OMAStatements.S_mse_83334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_83334.main := by
  intro R _ h h2
  have step : ∀ a b : R, a ^ 2 * b = b * a ^ 2 := by
    intro a b
    have e := h a (b + 1)
    have e2 := h a b
    have x1 : (a * (b + 1)) ^ 2 = (a * b) ^ 2 + a * b * a + a ^ 2 * b + a ^ 2 := by noncomm_ring
    have x2 : ((b + 1) * a) ^ 2 = (b * a) ^ 2 + b * a ^ 2 + a * b * a + a ^ 2 := by noncomm_ring
    rw [x1, x2, e2] at e
    have h3 : a ^ 2 * b - b * a ^ 2 = 0 := by
      calc a ^ 2 * b - b * a ^ 2
          = ((b * a) ^ 2 + a * b * a + a ^ 2 * b + a ^ 2) - ((b * a) ^ 2 + b * a ^ 2 + a * b * a + a ^ 2) := by
            noncomm_ring
        _ = 0 := by rw [e, sub_self]
    exact sub_eq_zero.mp h3
  intro a b
  have e := step (a + 1) b
  have h4 : (a + 1) ^ 2 * b - b * (a + 1) ^ 2 = 2 * (a * b - b * a) + (a ^ 2 * b - b * a ^ 2) := by
    noncomm_ring
  rw [e, sub_self, step a b, sub_self, add_zero] at h4
  exact sub_eq_zero.mp (h2 _ h4.symm)
