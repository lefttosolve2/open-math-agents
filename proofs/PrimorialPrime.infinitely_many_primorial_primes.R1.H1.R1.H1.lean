import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1

-- Step PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1.H1: hypothesis H1 of reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1
-- Credit: @DmitriyBereza
-- uses note #1003408
-- H1 := (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime) →   ({q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q}.Infinite)

private lemma add_one_le_kthPrimorial (n : ℕ) : n + 1 ≤ Nat.kthPrimorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.kthPrimorial_succ]
    have hstep := Nat.mul_le_mul ih (Nat.prime_nth_prime n).two_le
    omega

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, _, hp⟩ := h (N + 2)
  have hp' : (Nat.kthPrimorial n - 1).Prime := by
    simpa only [Nat.kthPrimorial] using hp
  have hle := add_one_le_kthPrimorial n
  exact ⟨Nat.kthPrimorial n - 1, ⟨hp', n, by omega⟩, by omega⟩
