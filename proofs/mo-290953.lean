import OMAStatements.S_mo_290953

-- Proof against a statement another account has sent (pull request 150436); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290953.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α h0 h1 hr hq hrs hqs i
  refine ⟨fun j => ?_, ?_⟩
  · have := hr j
    have := hq i j
    have : 0 ≤ 1 - α := by linarith
    positivity
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrs, hqs i]
    ring
