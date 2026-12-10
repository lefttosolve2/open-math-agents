import OMAReductions.R_oeis_a336943_R1

-- Source: @DevinWatson, PR #244885 (Sophie Germain factorization).
theorem OMA.solution : OMA.R_oeis_a336943_R1.H1 := by
  intro n p hp hd
  have hp₂ : p ≠ 2 := by
    intro h
    subst p
    have hz := (ZMod.natCast_eq_zero_iff _ 2).mpr hd
    push_cast at hz
    change (44745755 : ZMod 2) ^ 4 + 2 ^ (4 * n + 2) = 0 at hz
    rw [pow_add, show (44745755 : ZMod 2) = 1 by decide,
      show (2 : ZMod 2) = 0 by decide, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at hz
    exact one_ne_zero hz
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  let a : ZMod p := 44745755
  let b : ZMod p := 2 ^ n
  have hb : b ≠ 0 := pow_ne_zero n htwo
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at hz
  change a ^ 4 + (2 : ZMod p) ^ (4 * n + 2) = 0 at hz
  have he : (2 : ZMod p) ^ (4 * n + 2) = 4 * b ^ 4 := by
    dsimp [b]
    rw [show 4 * n + 2 = n * 4 + 2 by omega, pow_add, pow_mul]
    ring
  rw [he] at hz
  have hfac : ((a + b) ^ 2 + b ^ 2) * ((a - b) ^ 2 + b ^ 2) = 0 := by
    calc
      _ = a ^ 4 + 4 * b ^ 4 := by ring
      _ = 0 := hz
  have h3 : p % 4 ≠ 3 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb (eq_neg_iff_add_eq_zero.mpr h)
    · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb (eq_neg_iff_add_eq_zero.mpr h)
  rcases hp.eq_two_or_odd with h | h
  · exact (hp₂ h).elim
  · omega
