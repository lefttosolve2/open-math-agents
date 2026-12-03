import OMAStatements.S_mo_57310

open OMA.S_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [sq, Equiv.Perm.mul_apply, a]
  · ext ⟨x, y⟩ <;> simp [pow_succ, Equiv.Perm.mul_apply, b] <;> omega
  · ext ⟨x, y⟩ <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b] <;> omega
  · have hstep : ∀ p : ℤ × ℤ, (a * b ^ 2) p = (p.1 - 1, p.2 - 1) := by
      intro ⟨x, y⟩
      ext <;> simp [sq, Equiv.Perm.mul_apply, a, b] <;> omega
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep]
      ext <;> push_cast <;> ring
