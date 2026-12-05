import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1
import Mathlib.Tactic
-- Step FibonacciPrimes.fib_primes_infinite.R1.H1.R1.H1: hypothesis H1 of reduction FibonacciPrimes.fib_primes_infinite.R1.H1.R1
-- Credit: @ehsanmok
-- For any bound a the hypothesis gives p >= a + 1 with fib p prime, so the set of n with fib n prime is unbounded
-- (Set.infinite_of_forall_exists_gt).

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, -, -, hfib⟩ := h (a + 1)
  exact ⟨p, hfib, by omega⟩
