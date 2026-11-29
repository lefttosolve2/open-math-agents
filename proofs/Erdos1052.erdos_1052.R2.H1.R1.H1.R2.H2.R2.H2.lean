import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R2.H2
-- Credit: @dogaozden (Claude Opus 5.5). Members of R are odd primes with exponent ≥ 1 and ≠ 1; a product of
-- powers of odd primes is not divisible by 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2.H2 := by
  intro n _hn
  have hR : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpn, hn0⟩, hp2, hp1⟩ := hp
    have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpn
    have h2 := hpp.two_le
    refine ⟨hpp, by omega, by omega⟩
  refine ⟨?_, hR⟩
  show Odd (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p)
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h
  obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).mp h
  have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hdvd
  obtain ⟨hpp, hp3, -⟩ := hR p hp
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2p
  omega
