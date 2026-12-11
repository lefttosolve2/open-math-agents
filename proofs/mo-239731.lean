import OMAStatements.S_mo_239731

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := fun a b c h => by
  rw [Nat.gcd_assoc, Nat.Coprime.gcd_mul_right_cancel 2 h]; exact ⟨rfl, fun h => by simp [h.gcd_eq_one]⟩
