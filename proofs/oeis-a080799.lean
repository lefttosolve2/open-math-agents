import OMAStatements.S_oeis_a080799

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a080799

theorem solution_proof :
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, ¬ hasTargetBlock 3 n k) ∧
    Odd (7 : ℕ) ∧ step 3 7 = 22 ∧
    (∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, hasTargetBlock 1 n k) := by
  refine ⟨?_, by decide, by decide, ⟨7, by decide, 0, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  intro n _ k h
  have h0 := h.1
  have h1 := h.2.1
  rw [Function.iterate_succ_apply', h0] at h1
  norm_num [step] at h1

end OMA.S_oeis_a080799

theorem OMA.solution : type_of% @OMA.S_oeis_a080799.main :=
  OMA.S_oeis_a080799.solution_proof
