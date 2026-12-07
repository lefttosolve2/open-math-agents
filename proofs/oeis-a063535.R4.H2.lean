import OMAReductions.R_oeis_a063535_R4

/-- At the consecutive primes 7 and 11, the proposed squared gap bound reads 16 < 14. -/
theorem OMA.disproof : ¬ OMA.R_oeis_a063535_R4.H2 := by
  intro bound
  have p7 : Nat.nth Nat.Prime 3 = 7 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)
    rwa [show Nat.count Nat.Prime 7 = 3 from by decide] at h
  have p11 : Nat.nth Nat.Prime 4 = 11 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)
    rwa [show Nat.count Nat.Prime 11 = 4 from by decide] at h
  have h := bound 3
  change (Nat.nth Nat.Prime 4 - Nat.nth Nat.Prime 3) ^ 2 < 2 * Nat.nth Nat.Prime 3 at h
  rw [p7, p11] at h
  norm_num at h
