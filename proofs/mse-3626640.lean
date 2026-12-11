import OMAStatements.S_mse_3626640

-- Problem: How were the five large solutions to the Fermat-Catalan conjecture found?
-- Upstream: formal-conjectures statements/mse-3626640.lean:0 (declaration OMA.S_mse_3626640.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Each of the five listed primitive solutions is verified directly: after unfolding
-- IsSolution, every part (positivity of the bases and exponents, pairwise coprimality
-- of the bases, the reciprocal exponent bound, and the power identity) is concrete
-- arithmetic on numbers below 10^15, decided by the kernel.

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mse_3626640.IsSolution
    decide
  · unfold OMA.S_mse_3626640.IsSolution
    decide
  · unfold OMA.S_mse_3626640.IsSolution
    decide
  · unfold OMA.S_mse_3626640.IsSolution
    decide
  · unfold OMA.S_mse_3626640.IsSolution
    decide
