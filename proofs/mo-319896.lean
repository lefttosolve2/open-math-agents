import OMAStatements.S_mo_319896

-- Problem: Does the Hurwitz action of the braid group on rank-into-rank embeddings tend to increase the critical points?
-- Upstream: formal-conjectures statements/mo-319896.lean:0 (declaration OMA.S_mo_319896.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hsd n
  refine ⟨?_, ?_⟩
  · intro i h x
    funext k
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : k.val = i
    · simp [h0, show i ≠ i + 1 + 1 by omega, show i + 1 + 1 ≠ i by omega]
      exact (hsd _ _ _).symm
    by_cases h1 : k.val = i + 1
    · simp [h1, show i ≠ i + 1 + 1 by omega, show i + 1 + 1 ≠ i by omega]
    by_cases h2 : k.val = i + 2
    · simp [h2, show i ≠ i + 1 + 1 by omega, show i + 1 + 1 ≠ i by omega]
    · simp [h0, h1, h2]
  · intro i j hi hj x hij
    funext k
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : k.val = i
    · simp [h0, show i ≠ j by omega, show i ≠ j + 1 by omega, show i + 1 ≠ j by omega,
        show i + 1 ≠ j + 1 by omega]
    by_cases h1 : k.val = i + 1
    · simp [h1, show i + 1 ≠ j by omega, show i ≠ j by omega, show i ≠ j + 1 by omega,
        show i + 1 ≠ j + 1 by omega]
    by_cases h2 : k.val = j
    · simp [h2, show j ≠ i by omega, show j ≠ i + 1 by omega, show j + 1 ≠ i by omega,
        show j + 1 ≠ i + 1 by omega]
    by_cases h3 : k.val = j + 1
    · simp [h3, show j + 1 ≠ i by omega, show j + 1 ≠ i + 1 by omega, show j ≠ i by omega,
        show j ≠ i + 1 by omega]
    · simp [h0, h1, h2, h3]
