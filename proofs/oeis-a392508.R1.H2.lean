import OMAReductions.R_oeis_a392508_R1

/-! The proposed three-times-a-prime branch would give a prime strictly between
a prime and its immediate successor. The same exclusion holds starting at any natural number. -/

open OMA.S_oeis_a392508

theorem OMA.solution : OMA.R_oeis_a392508_R1.H2 := by
  intro p _ h hp
  have := (OMA.R_oeis_a392508_R1.np_spec p).1
  have : nextPrime p ≤ _ := Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨by omega, hp⟩
  omega
