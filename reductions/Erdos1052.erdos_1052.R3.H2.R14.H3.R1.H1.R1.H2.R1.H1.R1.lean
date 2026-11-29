import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1_H1_R1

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
    ∀ q ∈ (P - 1).primeFactors, q ≤ K

def H2 : Prop :=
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
    ∀ q ∈ (∑ i ∈ Finset.range (n.factorization P), P ^ i).primeFactors, q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A, base⟩ ⟨B, geom⟩
  refine ⟨max A B, ?_⟩
  intro n P r hn a hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2 q h
  have hb := base n P r hn hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2
  have hg := geom n P r hn hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2
  have fac : (∑ i ∈ Finset.range (n.factorization P), P ^ i) * (P - 1) =
      P ^ n.factorization P - 1 := geom_sum_mul_of_one_le (by omega) _
  rw [← fac] at h
  obtain ⟨prime, dvd, nz⟩ := Nat.mem_primeFactors.mp h
  rcases prime.dvd_mul.mp dvd with left | right
  · exact (hg q (Nat.mem_primeFactors.mpr ⟨prime, left, left_ne_zero_of_mul nz⟩)).trans
      (le_max_right _ _)
  · exact (hb q (Nat.mem_primeFactors.mpr ⟨prime, right, by omega⟩)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1_H1_R1
