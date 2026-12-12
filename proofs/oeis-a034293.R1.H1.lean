import OMAReductions.R_oeis_a034293_R1
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Direct computation: the decimal digits of 2^168 are evaluated by norm_num and contain no 2.

theorem OMA.solution : OMA.R_oeis_a034293_R1.H1 := by
  unfold OMA.R_oeis_a034293_R1.H1 OMA.S_oeis_a034293.IsTerm
  norm_num
