import OMAReductions.R_oeis_a139804_R1

theorem OMA.solution : OMA.R_oeis_a139804_R1.H1 := by
  rintro n m ⟨hm, hp⟩ hm1
  have hgt : ∀ q : ℕ, q.Prime → q ∣ m → 3 ^ n < q := fun q hq hqm => by
    by_contra h
    have := hq.two_le
    have := Nat.self_le_factorial (3 ^ n)
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_add (Nat.dvd_factorial hq.pos (by omega)) hqm) with h1 | h2 <;> omega
  refine ⟨hgt, or_iff_not_imp_left.2 fun hnp => ?_⟩
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt (hgt _ (Nat.minFac_prime hm1) (Nat.minFac_dvd m))) 2).trans
    (Nat.minFac_sq_le_self (by omega) hnp)
