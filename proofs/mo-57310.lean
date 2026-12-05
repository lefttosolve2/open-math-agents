import OMAStatements.S_mo_57310

namespace OMA.P_mo_57310

open OMA.S_mo_57310

theorem solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [a, pow_two]
  · ext ⟨x, y⟩ <;> simp [b, pow_succ] <;> ring
  · ext ⟨x, y⟩ <;> simp [a, b, pow_succ] <;> ring
  · have hstep : ∀ p : ℤ × ℤ, (a * b ^ 2) p = (p.1 - 1, p.2 - 1) := by
      intro ⟨x, y⟩
      simp [a, b, pow_two]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep]
      ext <;> push_cast <;> ring

end OMA.P_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main :=
  OMA.P_mo_57310.solution
