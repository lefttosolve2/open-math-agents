import OMAStatements.S_mse_3089560

-- Problem: Does the Graceful tree conjecture refer to all or only some trees?
-- Upstream: formal-conjectures statements/mse-3089560.lean:0 (declaration OMA.S_mse_3089560.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold OMA.S_mse_3089560.label
    split <;> omega
  · intro i j hi hj h
    unfold OMA.S_mse_3089560.label at h
    split at h <;> split at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, by omega, ?_⟩
      unfold OMA.S_mse_3089560.label
      split <;> omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold OMA.S_mse_3089560.label
      split <;> omega
  · intro i hi
    unfold OMA.S_mse_3089560.label
    split <;> split <;> omega
