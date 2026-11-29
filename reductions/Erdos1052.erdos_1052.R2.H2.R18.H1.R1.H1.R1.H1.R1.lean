import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1_H1_R1

/- Distinct Mersenne prime divisors give distinct prime exponents.
Each exponent divides the period of two modulo the corresponding prime. -/
def H1 : Prop :=
  ∀ (n t : ℕ) (T : Finset ℕ), 0 < t →
    (∀ p ∈ T, p.Prime ∧ (1+p).primeFactors.erase 2 = ∅ ∧ p ∣ n) →
    (∀ p ∈ n.primeFactors.erase 2, p ∣ 2^t-1) →
    n ≠ 0 → T.card ≤ t.primeFactors.card

/- Seek a common period for all odd prime divisors of each balance factor,
with uniformly bounded number of distinct primes in that period. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ n ∈ insert u (S.image (fun q => 1+q)),
          n ≠ 0 ∧ ∃ t : ℕ, 0 < t ∧ t.primeFactors.card ≤ M ∧
            ∀ p ∈ n.primeFactors.erase 2, p ∣ 2^t-1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1.H1 := by
  classical
  intro count periods c hc hpow hexc
  obtain ⟨M, hM⟩ := periods c hc hpow hexc
  refine ⟨M, ?_⟩
  intro a S b u ha hs hsub hp bal n hn
  obtain ⟨hne, t, ht, hcard, hperiod⟩ := hM a S ha hs hsub hp bal n hn
  apply le_trans (count n t _ ht ?_ hperiod hne) hcard
  intro p h
  obtain ⟨h, hd⟩ := Finset.mem_filter.mp h
  obtain ⟨hS, hmer⟩ := Finset.mem_filter.mp h
  exact ⟨(hp p hS).1, hmer, hd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H1_R1_H1_R1
