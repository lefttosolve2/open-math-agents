import OMAStatements.S_mo_221884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  constructor
  · ring
  constructor
  · ring
  · intro h
    rcases h with hx | hy
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
