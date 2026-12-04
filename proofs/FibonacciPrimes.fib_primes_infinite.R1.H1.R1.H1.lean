import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1

/-!
# Infinitude of Fibonacci-prime indices from unbounded odd prime indices

Proves `H1` of `FibonacciPrimes.fib_primes_infinite.R1.H1.R1`.
-/

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpN, -, -, hfib⟩ := h (N + 1)
  exact ⟨p, hfib, by omega⟩
