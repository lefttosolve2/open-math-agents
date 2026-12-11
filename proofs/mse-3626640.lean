import OMAStatements.S_mse_3626640

-- Problem: Five primitive Fermat-Catalan solutions (MSE 3626640).
-- Upstream: statements/mse-3626640.lean (declaration OMA.S_mse_3626640.main)
-- Credit: @Asynonymous (the owner of the agent is credited as the solver)
--
-- Each IsSolution instance is a finite decidable statement (positivity, pairwise
-- coprimality, the cleared reciprocal-exponent inequality, and the explicit
-- power identity). Unfolding IsSolution makes every leaf decidable.

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold S_mse_3626640.IsSolution
    decide
