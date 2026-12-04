import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1

/-!
# Solution to `PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1.H1`

Shows that arbitrarily large indices `n ≥ 2` with `(∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1`
prime yield infinitely many Kummer primorial primes, using `n < 2 ^ n ≤ p_n#`.
-/

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨n, hMn, -, hp⟩ := h (M + 2)
  have hpow : 2 ^ n ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    calc 2 ^ n
        = ∏ _i ∈ Finset.range n, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod' fun i _ => (Nat.prime_nth_prime i).two_le
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨(∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1, ⟨hp, n, ?_⟩, ?_⟩
  · change (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1 + 1 =
      ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
    omega
  · omega
