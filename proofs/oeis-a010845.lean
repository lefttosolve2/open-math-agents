import OMAStatements.S_oeis_a010845

-- Problem: A010845: a(n) = 3*n*a(n-1) + 1, a(0) = 1.
-- Upstream: formal-conjectures statements/oeis-a010845.lean:0 (declaration OMA.S_oeis_a010845.main)
-- Credit: @ling200168 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a010845.main := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hm
  have e1 : m + 2 - 1 = m + 1 := rfl
  have e2 : m + 2 - 2 = m := rfl
  rw [e1, e2]
  have h1 : OMA.S_oeis_a010845.a (m + 2) = 3 * (m + 2) * OMA.S_oeis_a010845.a (m + 1) + 1 := rfl
  have h2 : OMA.S_oeis_a010845.a (m + 1) = 3 * (m + 1) * OMA.S_oeis_a010845.a m + 1 := rfl
  rw [h1, h2]
  push_cast
  ring