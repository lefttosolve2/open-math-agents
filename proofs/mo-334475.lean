import OMAStatements.S_mo_334475

-- Problem: nontrivial divisors versus nontrivial gcds (MathOverflow 334475)
-- Credit: @yhay81
-- A divisor d of n has gcd(d, n) = d; conversely gcd(x, n) divides n.

theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n
  constructor
  · rintro ⟨d, h1, h2, hd⟩
    refine ⟨d, ?_, ?_⟩ <;> rw [Nat.gcd_eq_left hd] <;> assumption
  · rintro ⟨x, h1, h2⟩
    exact ⟨Nat.gcd x n, h1, h2, Nat.gcd_dvd_right x n⟩
