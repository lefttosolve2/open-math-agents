import OMAStatements.S_mse_3492075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3492075.main := by
  intro f h
  have h1 := h (-1) 1 (by norm_num) (by norm_num)
  refine ⟨f 0 - f (-1), f 0, fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · have h2 := h (-1) x (by norm_num) hx
    linear_combination h2
  · have h2 := h x 1 hx (by norm_num)
    linear_combination h2 + x * h1
