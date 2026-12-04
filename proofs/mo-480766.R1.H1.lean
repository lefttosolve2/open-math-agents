import OMAReductions.R_mo_480766_R1
import Mathlib

-- Step mo-480766.R1.H1: hypothesis H1 of reduction mo-480766.R1 (two integer evaluations).

theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  show (-1 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (-1 : ℤ) ^ 2 + 1 ≠ 0 ∧
    (0 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (0 : ℤ) ^ 2 + 1 = 0
  norm_num
