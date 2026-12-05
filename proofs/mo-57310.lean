import OMAStatements.S_mo_57310

-- Problem: mo-57310
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.a]
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.b]
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.a, OMA.S_mo_57310.b] <;> ring
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [pow_succ, OMA.S_mo_57310.a, OMA.S_mo_57310.b] <;> omega
