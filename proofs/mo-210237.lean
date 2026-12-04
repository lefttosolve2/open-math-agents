import OMAStatements.S_mo_210237

-- Problem: Type theory: can multiple elimination rules be defined, in principle?
-- Upstream: formal-conjectures statements/mo-210237.lean:0 (declaration OMA.S_mo_210237.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_210237 in
theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨?_, ?_⟩
  · intro α z step
    have key : ∀ n : ℕ, (stepPair step)^[n] (0, z) = (n, Nat.rec z step n) := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro n
      rw [key n]
    · intro n
      rw [key (n + 1), key n]
    · intro n
      rw [key n]
  · intro α z step n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
