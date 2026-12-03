import OMAStatements.S_mse_2392628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2392628.main := by
  intro f
  constructor
  · intro h x hx
    have h1 := h x hx
    have h2 := h (1 / x) (one_div_ne_zero hx)
    rw [one_div_one_div] at h2
    linarith
  · intro h x hx
    rw [h x hx, h (1 / x) (one_div_ne_zero hx), one_div_one_div]
    ring
