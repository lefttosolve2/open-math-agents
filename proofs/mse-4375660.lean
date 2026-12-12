import OMAStatements.S_mse_4375660
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4375660.main := by
  intro h
  have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := orderOf_eq_prime (by decide) (by decide)
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 3 = Multiplicative.ofAdd (1 : ZMod 2) := by decide
  have h3 := h (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) (by rw [h2, h1])
  rw [h1] at h3
  norm_num at h3
