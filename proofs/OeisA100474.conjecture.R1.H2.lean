import OMAReductions.R_OeisA100474_conjecture_R1
import Mathlib

-- Step OeisA100474.conjecture.R1.H2: hypothesis H2 of reduction OeisA100474.conjecture.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA100474


theorem OMA.solution : OMA.R_OeisA100474_conjecture_R1.H2 := by
  unfold OMA.R_OeisA100474_conjecture_R1.H2
  intro n hn
  interval_cases n
  · rw [OeisA100474.a]; exact Nat.not_prime_zero
  · rw [OeisA100474.a]; exact Nat.not_prime_one
