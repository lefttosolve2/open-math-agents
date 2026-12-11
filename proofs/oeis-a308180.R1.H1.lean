import OMAReductions.R_oeis_a308180_R1
import Mathlib

-- Step oeis-a308180.R1.H1: hypothesis H1 of reduction oeis-a308180.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a308180


theorem OMA.solution : OMA.R_oeis_a308180_R1.H1 := by
  intro T hT
  have h := hT 0 0 le_rfl
  rw [h]
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro x' y' hy hp _
  rcases hp with hp | hp <;> omega
