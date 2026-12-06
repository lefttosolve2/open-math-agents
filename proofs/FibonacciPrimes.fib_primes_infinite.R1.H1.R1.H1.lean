import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1
import Mathlib

/-!
# FibonacciPrimes.fib_primes_infinite.R1.H1.R1.H1: unbounded Fibonacci-prime indices

Witnesses `p ≥ N` with `fib p` prime for every `N` make the index set infinite.
-/

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1.H1 := by
  intro hA
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, -, -, hf⟩ := hA (a + 1)
  exact ⟨p, hf, by omega⟩
