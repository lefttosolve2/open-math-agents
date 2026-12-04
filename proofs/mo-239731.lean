import OMAStatements.S_mo_239731

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c h
  have he : Nat.gcd (Nat.gcd a (2*b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, Nat.gcd_comm (2*b) c, Nat.Coprime.gcd_mul_right_cancel_right 2 h, Nat.gcd_comm c 2]
  exact ⟨he, fun hc => by rw [he, hc.gcd_eq_one, Nat.gcd_one_right]⟩
