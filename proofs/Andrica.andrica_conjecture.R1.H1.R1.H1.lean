import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1

-- Credit: @ledester
-- A composite has a least prime divisor below k+1. Every possible
-- divisor below five shares a factor with six.
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H1 := by
  constructor
  · intro x hx h
    interval_cases x <;> decide
  intro k p hk hl hu hw sieve
  by_contra composite
  have large : 1 < p := by nlinarith
  have prime := Nat.minFac_prime large.ne'
  have divides := Nat.minFac_dvd p
  have bound := Nat.minFac_sq_le_self (by omega : 0 < p) composite
  apply sieve p.minFac prime _ (by nlinarith) divides
  have := prime.two_le
  by_contra! small
  interval_cases p.minFac <;> omega
