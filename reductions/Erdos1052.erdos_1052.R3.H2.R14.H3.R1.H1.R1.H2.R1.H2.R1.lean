import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1_H2_R1

/-- A uniform bound on the smaller primes supplying the maximal prime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → P % 4 = 1 → 2 * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n → (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a + 1 →
      2 ^ (padicValNat 2 a + 1) ∣ q - 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ n.factorization r →
      2 ^ (padicValNat 2 (n.factorization r) + 1) ∣ q - 1) →
    r ≤ K

/-- Among bounded supplier primes the exponents are uniformly bounded. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ E : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → P % 4 = 1 → 2 * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n → (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a + 1 →
      2 ^ (padicValNat 2 a + 1) ∣ q - 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ n.factorization r →
      2 ^ (padicValNat 2 (n.factorization r) + 1) ∣ q - 1) →
    r ≤ B → n.factorization r ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨B, bases⟩ exponents
  obtain ⟨E, expBound⟩ := exponents B
  refine ⟨1 + B ^ E, ?_⟩
  intro n P r hn a hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2 q hqmem
  have rb := bases n P r hn hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2
  have eb := expBound n P r hn hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2 rb
  have qb := hcl q (Nat.prime_of_mem_primeFactors hqmem)
    (by simpa [Nat.add_comm] using Nat.dvd_of_mem_primeFactors hqmem)
  have powerBound : r ^ n.factorization r ≤ B ^ E :=
    (Nat.pow_le_pow_left rb _).trans (Nat.pow_le_pow_right (by omega : 0 < B) eb)
  have pb := Nat.le_of_dvd (by omega : 0 < 1 + r ^ n.factorization r) hd
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1_H2_R1
