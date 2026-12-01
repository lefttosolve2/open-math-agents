import OMAStatements.S_mo_421926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421926.main := by
  constructor
  · decide +kernel
  · intro x y h
    constructor
    · nlinarith [sq_nonneg (x + 2), sq_nonneg y]
    constructor
    · nlinarith [sq_nonneg (x - 2), sq_nonneg y]
    constructor
    · nlinarith [sq_nonneg x, sq_nonneg (y + 2)]
    · nlinarith [sq_nonneg x, sq_nonneg (y - 2)]