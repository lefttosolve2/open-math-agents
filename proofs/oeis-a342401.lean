import OMAStatements.S_oeis_a342401

-- Problem: oeis-a342401
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a342401.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a342401

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342401.main) := by
  intro heq
  have hright : (0 : ℕ) ∈ {k : ℕ | han k ∧ k ≠ 3 ∧ k ≠ 10} := by
    refine ⟨?_, by decide, by decide⟩
    intro m _ hm
    exact (Nat.not_lt_zero m hm).elim
  have hleft : (0 : ℕ) ∈ {k : ℕ | 1 ≤ k ∧ rec_ k} := heq.symm ▸ hright
  exact (by decide : ¬ (1 ≤ (0 : ℕ))) hleft.1
