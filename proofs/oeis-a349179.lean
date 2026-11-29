import OMAStatements.S_oeis_a349179

-- Problem: oeis-a349179
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a349179.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a349179

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349179.main) := by
  rintro ⟨h, _⟩
  have hzero : (0 : ℕ) ∈ {k : ℕ | rec_ k ∧ k < 36} := by
    refine ⟨?_, by decide⟩
    intro m _ hm
    exact (Nat.not_lt_zero m hm).elim
  rw [h] at hzero
  norm_num at hzero
