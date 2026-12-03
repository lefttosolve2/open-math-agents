import OMAStatements.S_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · ext ⟨x, y⟩ <;> simp [sq, OMA.S_mo_57310.a]
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.b] <;> ring
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.a, OMA.S_mo_57310.b] <;> ring
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [sq, OMA.S_mo_57310.a, OMA.S_mo_57310.b]
      first | ring | (constructor <;> ring)
