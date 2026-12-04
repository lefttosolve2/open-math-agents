import OMAReductions.R_oeis_a168253_R1

-- Step oeis-a168253.R1.H1: hypothesis H1 of reduction oeis-a168253.R1
-- The primes around 5 are 3 and 7, so the gap ratio is 2/2 = 1, with denominator 1.

open OMA.S_oeis_a168253 in
theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  show good 1 5
  have hc : Nat.count Nat.Prime 5 = 2 := by
    simp [Nat.count_succ]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hc]
  simp [Nat.nth_prime_one_eq_three, Nat.nth_prime_three_eq_seven]
