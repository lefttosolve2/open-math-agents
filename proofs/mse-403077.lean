import OMAStatements.S_mse_403077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_403077.main := by
  intro s x y h
  subst h
  refine ⟨by nlinarith [sq_nonneg (x - y)], ?_⟩
  constructor
  · intro e
    have h0 : (x - y) ^ 2 = 0 := by nlinarith
    have h1 : x - y = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
    linarith
  · intro e
    subst e
    ring
