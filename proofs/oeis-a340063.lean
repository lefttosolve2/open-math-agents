import OMAStatements.S_oeis_a340063

-- Problem: A340063: The primes appear in their natural order and the absolute difference between two successive primes is the sum of the digits betwee
-- Upstream: formal-conjectures statements/oeis-a340063.lean:0 (declaration OMA.S_oeis_a340063.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  rintro ⟨a, ha, _, hrange⟩
  have h1 : 1 ∈ Set.range a := ⟨1, ha.2.2.1⟩
  rw [hrange] at h1
  simp only [Set.mem_Ioi] at h1
  omega
