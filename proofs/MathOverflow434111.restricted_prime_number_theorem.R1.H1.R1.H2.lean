import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1

-- Step MathOverflow434111.restricted_prime_number_theorem.R1.H1.R1.H2: S k = 2 + (k - 1 odd primes),
-- so S k is even exactly when k is odd (k ≥ 1). For odd k ≥ 3, S k is even and S k ≥ S 2 = 5,
-- hence not prime.

namespace OMA.MO434111

lemma odd_nth (i : ℕ) (hi : 1 ≤ i) : Odd (Nat.nth Nat.Prime i) := by
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime i :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  exact hp.odd_of_ne_two (by omega)

lemma parity (k : ℕ) (hk : 1 ≤ k) : (MathOverflow434111.S k % 2 = 0 ↔ k % 2 = 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simp [MathOverflow434111.S, Nat.nth_prime_zero_eq_two]
    · have ih' := ih hpos
      have hodd := odd_nth k hpos
      rw [Nat.odd_iff] at hodd
      have hS : MathOverflow434111.S (k + 1) = MathOverflow434111.S k + Nat.nth Nat.Prime k := by
        simp [MathOverflow434111.S, Finset.sum_range_succ]
      rw [hS]
      omega

end OMA.MO434111

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1.H2 := by
  unfold OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1.H2
  intro k hk hprime
  by_contra hodd
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hodd
  have heven : MathOverflow434111.S k % 2 = 0 := (OMA.MO434111.parity k (by omega)).mpr hodd
  have hle : MathOverflow434111.S 2 ≤ MathOverflow434111.S k := by
    unfold MathOverflow434111.S
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 2 ≤ k))
  have h2 : MathOverflow434111.S 2 = 5 := by
    simp [MathOverflow434111.S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
  have := hprime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero heven)
  omega
