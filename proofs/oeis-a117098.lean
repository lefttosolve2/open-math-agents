import OMAStatements.S_oeis_a117098

lemma a117098_nextPrime_prime {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a117098.nextPrime p = p := by
  unfold OMA.S_oeis_a117098.nextPrime
  apply le_antisymm
  · exact Nat.find_min' _ ⟨le_refl p, hp⟩
  · exact (Nat.find_spec (Nat.exists_infinite_primes p)).1

lemma a117098_nextPrime_one : OMA.S_oeis_a117098.nextPrime 1 = 2 := by
  unfold OMA.S_oeis_a117098.nextPrime
  apply le_antisymm
  · exact Nat.find_min' _ ⟨by norm_num, Nat.prime_two⟩
  · exact (Nat.find_spec (Nat.exists_infinite_primes 1)).2.two_le

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a117098.main) := by
  intro h
  obtain ⟨K, hK⟩ := h.2.1 1 Nat.one_pos
  obtain ⟨p, hpK, hp⟩ := Nat.exists_infinite_primes K
  have hmem : (1 : ℕ) ∈ OMA.S_oeis_a117098.A p := by
    refine ⟨Nat.one_pos, ?_⟩
    rw [mul_one, a117098_nextPrime_prime hp, a117098_nextPrime_one]
    have := hp.two_le
    omega
  have hc := (hK p hpK hp).1 hmem
  exact absurd hc.1 (lt_irrefl 1)
