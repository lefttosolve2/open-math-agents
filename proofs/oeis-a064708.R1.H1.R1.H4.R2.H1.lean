import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R2
import Mathlib

-- Step oeis-a064708.R1.H1.R1.H4.R2.H1: hypothesis H1 of reduction oeis-a064708.R1.H1.R1.H4.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H4_R2.H1 := by
  intro h
  have h₀ : (Nat.primeFactors 1).card = 2 := h 0 (by decide)
  simp at h₀
