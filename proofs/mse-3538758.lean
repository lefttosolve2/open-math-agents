import OMAStatements.S_mse_3538758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3538758.main := by
  intro f a b _ ha hb x
  have h1 := ha (x + a - 2 * b)
  have h2 := hb (b - x)
  rw [show x + 2 * (a - b) = a + (x + a - 2 * b) by ring, h1, show a - (x + a - 2 * b) = b + (b - x) by ring, h2,
    show b - (b - x) = x by ring]
