import OMAStatements.S_oeis_a273798

open OMA.S_oeis_a273798 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273798.main := by
  rintro _ ⟨m, p, hp, bound, rfl⟩
  have pos : 0 < 2 ^ m * p := Nat.mul_pos (by positivity) hp.pos
  have valuation := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp (dvd_mul_right (2 ^ m) p)
  have odd_le : oddPart (2 ^ m * p) ≤ p :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide) valuation))
  exact ⟨pos, by nlinarith⟩
