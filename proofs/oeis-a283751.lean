import OMAStatements.S_oeis_a283751

-- n = p * b with p = minFac n <= b; witness b: digits are [0, p] (read as b^2 * p) or, if p = b, [0, 0, 1].
theorem OMA.solution : type_of% @OMA.S_oeis_a283751.main := fun n h1 h2 => by
  have := Nat.minFac_sq_le_self h1.le h2
  have := (Nat.minFac_prime h1.ne').two_le
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  generalize n.minFac = p at *
  subst hb
  have : p ≤ b := by nlinarith
  refine lt_of_le_of_lt (Nat.sInf_le ⟨by omega, ?_⟩) (by nlinarith : b < p * b)
  rw [mul_comm, Nat.digits_base_mul (by omega) (by omega)]
  rcases this.lt_or_eq with h | rfl <;> simp [Nat.ofDigits, pow_two, mul_assoc, mul_dvd_mul_iff_left, show p ≠ 0 by omega, *]
