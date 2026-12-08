import OMAReductions.R_oeis_a107926_R1
-- Step oeis-a107926.R1.H1: hypothesis H1 of reduction oeis-a107926.R1
-- Credit: @ehsanmok
-- Both primes c - i and c + i are at least 5, so neither is divisible by 3; the rest is
-- arithmetic modulo 3.

theorem OMA.solution : OMA.R_oeis_a107926_R1.H1 := by
  intro i c hic h5 hp hq
  have h3p : ¬ 3 ∣ (c - i) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have h3q : ¬ 3 ∣ (c + i) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have hp3 : (c - i) % 3 = 1 ∨ (c - i) % 3 = 2 := by omega
  have hq3 : (c + i) % 3 = 1 ∨ (c + i) % 3 = 2 := by omega
  constructor
  · intro hi
    have hi3 : i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hi3 with h | h <;> rcases hp3 with h' | h' <;> rcases hq3 with h'' | h'' <;> omega
  · intro hi h6
    rcases hp3 with h' | h' <;> omega
