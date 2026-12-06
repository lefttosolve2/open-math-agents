import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1

-- Step FibonacciPrimes.fib_primes_infinite.variant.R1.H1.R1.H1: hypothesis H1 of reduction FibonacciPrimes.fib_primes_infinite.variant.R1.H1.R1
-- Credit: @Stewasev
-- H1 := (∀ N : ℕ, ∃ p : ℕ, N < p ∧ 5 ≤ p ∧ p.Prime ∧ p.fib.Prime) →   ({n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime}.Infinite)

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, h5, -, hfp⟩ := h a
  exact ⟨p.fib, ⟨⟨p, rfl⟩, hfp⟩, lt_of_lt_of_le hp (Nat.le_fib_self h5)⟩
