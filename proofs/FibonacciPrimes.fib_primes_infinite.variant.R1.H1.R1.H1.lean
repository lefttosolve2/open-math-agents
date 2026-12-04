import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1

private lemma le_fib_of_ge_five : ∀ n : ℕ, 5 ≤ n → n ≤ n.fib
  | 5, _ => by decide
  | 6, _ => by decide
  | n + 7, _ => by
    have h1 : n + 5 ≤ (n + 5).fib := le_fib_of_ge_five (n + 5) (by omega)
    have h2 : n + 5 + 1 ≤ (n + 5 + 1).fib := le_fib_of_ge_five (n + 6) (by omega)
    rw [show n + 7 = (n + 5) + 2 from rfl, Nat.fib_add_two]
    omega

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt ?_
  intro M
  obtain ⟨p, hMp, hp5, _, hfp⟩ := h M
  refine ⟨p.fib, ⟨⟨p, rfl⟩, hfp⟩, ?_⟩
  exact lt_of_lt_of_le hMp (le_fib_of_ge_five p hp5)
