import OMAStatements.S_mse_4169380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4169380.main := by
  intro h
  have h1 : ((Int.gcd 2 4 : ℕ) : ℤ) = 2 := by norm_num
  have h2 := h.symm (x := 2) (y := 4) h1
  norm_num at h2
