import OMAStatements.S_mo_57310

-- Proof against a statement another account has sent (pull request 154387); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_57310.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [OMA.S_mo_57310.a, sq]
  · ext ⟨x, y⟩ <;> simp [OMA.S_mo_57310.b, pow_succ] <;> ring
  · ext ⟨x, y⟩ <;> simp [OMA.S_mo_57310.a, OMA.S_mo_57310.b, pow_succ] <;> ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [OMA.S_mo_57310.a, OMA.S_mo_57310.b, sq]
      ring
